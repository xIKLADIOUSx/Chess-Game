from __future__ import annotations

import copy
import tkinter as tk
import threading
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Tuple

try:
    import winsound  # type: ignore[import-untyped]
    _HAS_WINSOUND = True
except ImportError:
    _HAS_WINSOUND = False

BOARD_SIZE = 8
SQUARE_SIZE = 88
BOARD_MARGIN = 36

# ── Color Palette ──────────────────────────────────────────────────────
WINDOW_BG = "#0f0e17"
PANEL_BG = "#1a1a2e"
HEADER_BG = "#0f3460"
HEADER_ACCENT = "#e94560"
LIGHT_COLOR = "#ecd5ac"
DARK_COLOR = "#ae7b4e"
BOARD_EDGE = "#1c1510"
BOARD_EDGE_INNER = "#352a20"
SELECTED_COLOR = "#f5d547"
SELECTED_FILL = "#f5d54720"
LAST_MOVE_LIGHT = "#c8d84a"
LAST_MOVE_DARK = "#a5b030"
MOVE_HINT_COLOR = "#4ecdc4"
MOVE_HINT_RING = "#4ecdc4"
CAPTURE_HINT_COLOR = "#ff6b6b"
CAPTURE_HINT_FILL = "#ff6b6b"
CHECK_COLOR = "#ff2e63"
CHECK_GLOW_1 = "#ff2e63"
CHECK_GLOW_2 = "#ff6b8a"
LABEL_COLOR = "#8892b0"
BTN_BG = "#162447"
BTN_FG = "#e6e6e6"
BTN_HOVER = "#1f4068"
BTN_ACTIVE = "#1b998b"
ACCENT_WHITE = "#e0e0e0"
ACCENT_BLACK = "#0f0e17"
TEXT_MUTED = "#5a6a8a"
TEXT_PRIMARY = "#e6f1ff"
SIDEBAR_BG = "#1a1a2e"
MOVE_LIST_BG = "#0a0f1a"
MOVE_LIST_FG = "#8892b0"
CAPTURED_BG = "#0a0f1a"
TIMER_BG = "#0a0f1a"
TIMER_FG = "#ff2e63"
TIMER_FG_SAFE = "#4ecdc4"

# ── Piece rendering ────────────────────────────────────────────────────
PIECE_FONT_SIZE = 44
PIECE_FONT = ("Segoe UI Symbol", PIECE_FONT_SIZE)
PIECE_SHADOW_OFFSET = 2
WHITE_PIECE_FG = "#FFFFFF"
WHITE_PIECE_OUTLINE = "#c0a060"
BLACK_PIECE_FG = "#1a1a1a"
BLACK_PIECE_OUTLINE = "#444444"
PIECE_SHADOW_COLOR = "#00000080"

PIECE_SYMBOLS = {
    "wK": "♔", "wQ": "♕", "wR": "♖", "wB": "♗", "wN": "♘", "wP": "♙",
    "bK": "♚", "bQ": "♛", "bR": "♜", "bB": "♝", "bN": "♞", "bP": "♟",
}

# Smaller symbols for captured-pieces display
CAPTURED_FONT_SIZE = 16
CAPTURED_FONT = ("Segoe UI Symbol", CAPTURED_FONT_SIZE)

PIECE_VALUES = {"P": 1, "N": 3, "B": 3, "R": 5, "Q": 9, "K": 0}

# ── Sound Helpers ──────────────────────────────────────────────────────
def _play_sound(freq: int, dur: int) -> None:
    if not _HAS_WINSOUND:
        return
    try:
        threading.Thread(
            target=lambda: winsound.Beep(freq, dur), daemon=True  # type: ignore[attr-defined]
        ).start()
    except Exception:
        pass

def sound_move():
    _play_sound(600, 60)

def sound_capture():
    _play_sound(300, 100)

def sound_check():
    _play_sound(880, 150)

def sound_game_over():
    _play_sound(440, 200)
    _play_sound(330, 300)


# ── Data Classes ───────────────────────────────────────────────────────
@dataclass(frozen=True)
class Move:
    start: Tuple[int, int]
    end: Tuple[int, int]
    promotion: Optional[str] = None
    is_castling: bool = False
    is_en_passant: bool = False


# ── Algebraic-notation helper ──────────────────────────────────────────
_FILES = "abcdefgh"
_RANKS = "87654321"

def _square_name(r: int, c: int) -> str:
    return _FILES[c] + _RANKS[r]

def _move_to_san(board, move: Move, legal_moves: List[Move], in_check_after: bool, is_mate: bool) -> str:
    sr, sc = move.start
    er, ec = move.end
    piece = board[sr][sc]
    ptype = piece[1] if piece else ""
    dest = _square_name(er, ec)

    if move.is_castling:
        san = "O-O" if ec == 6 else "O-O-O"
    elif ptype == "P":
        if sc != ec:
            san = f"{_FILES[sc]}x{dest}"
        else:
            san = dest
        if move.promotion:
            san += f"={move.promotion}"
    else:
        san = ptype
        # Disambiguation
        same_piece_moves = [
            m for m in legal_moves
            if m.end == move.end and m.start != move.start
            and board[m.start[0]][m.start[1]] == piece
        ]
        if same_piece_moves:
            same_col = any(m.start[1] == sc for m in same_piece_moves)
            same_row = any(m.start[0] == sr for m in same_piece_moves)
            if not same_col:
                san += _FILES[sc]
            elif not same_row:
                san += _RANKS[sr]
            else:
                san += _FILES[sc] + _RANKS[sr]

        if board[er][ec] or move.is_en_passant:
            san += "x"
        san += dest

    if is_mate:
        san += "#"
    elif in_check_after:
        san += "+"
    return san


# ══════════════════════════════════════════════════════════════════════
#  GAME ENGINE
# ══════════════════════════════════════════════════════════════════════
class ChessGame:
    def __init__(self) -> None:
        self.board = self._starting_board()
        self.turn = "w"
        self.castling_rights = {"wK": True, "wQ": True, "bK": True, "bQ": True}
        self.en_passant_target: Optional[Tuple[int, int]] = None
        self.selected: Optional[Tuple[int, int]] = None
        self.game_over = False
        self.winner: Optional[str] = None
        self.message = "White to move"
        self.last_move: Optional[Move] = None

        # ── New state ──
        self.move_history: List[Move] = []
        self.san_history: List[str] = []
        self.state_history: List[dict] = []  # for undo
        self.captured_white: List[str] = []  # pieces captured BY white (black pieces)
        self.captured_black: List[str] = []  # pieces captured BY black (white pieces)
        self.halfmove_clock = 0  # for 50-move rule
        self.fullmove_number = 1
        self.in_check = False

    # ── Snapshot helpers for undo ──────────────────────────────────
    def _snapshot(self) -> dict:
        return {
            "board": copy.deepcopy(self.board),
            "turn": self.turn,
            "castling_rights": dict(self.castling_rights),
            "en_passant_target": self.en_passant_target,
            "game_over": self.game_over,
            "winner": self.winner,
            "message": self.message,
            "last_move": self.last_move,
            "captured_white": list(self.captured_white),
            "captured_black": list(self.captured_black),
            "halfmove_clock": self.halfmove_clock,
            "fullmove_number": self.fullmove_number,
            "in_check": self.in_check,
        }

    def _restore(self, snap: dict) -> None:
        self.board = snap["board"]
        self.turn = snap["turn"]
        self.castling_rights = snap["castling_rights"]
        self.en_passant_target = snap["en_passant_target"]
        self.game_over = snap["game_over"]
        self.winner = snap["winner"]
        self.message = snap["message"]
        self.last_move = snap["last_move"]
        self.captured_white = snap["captured_white"]
        self.captured_black = snap["captured_black"]
        self.halfmove_clock = snap["halfmove_clock"]
        self.fullmove_number = snap["fullmove_number"]
        self.in_check = snap["in_check"]
        self.selected = None

    def undo(self) -> bool:
        if not self.state_history:
            return False
        self._restore(self.state_history.pop())
        if self.move_history:
            self.move_history.pop()
        if self.san_history:
            self.san_history.pop()
        return True

    @staticmethod
    def _starting_board() -> List[List[str]]:
        return [
            ["bR", "bN", "bB", "bQ", "bK", "bB", "bN", "bR"],
            ["bP"] * BOARD_SIZE,
            [""] * BOARD_SIZE,
            [""] * BOARD_SIZE,
            [""] * BOARD_SIZE,
            [""] * BOARD_SIZE,
            ["wP"] * BOARD_SIZE,
            ["wR", "wN", "wB", "wQ", "wK", "wB", "wN", "wR"],
        ]

    @staticmethod
    def _in_bounds(r: int, c: int) -> bool:
        return 0 <= r < BOARD_SIZE and 0 <= c < BOARD_SIZE

    @staticmethod
    def _color(piece: str) -> str:
        return piece[0] if piece else ""

    @staticmethod
    def _ptype(piece: str) -> str:
        return piece[1] if piece else ""

    @staticmethod
    def _opponent(color: str) -> str:
        return "b" if color == "w" else "w"

    def _clone(self) -> "ChessGame":
        g = ChessGame()
        g.board = copy.deepcopy(self.board)
        g.turn = self.turn
        g.castling_rights = dict(self.castling_rights)
        g.en_passant_target = self.en_passant_target
        g.selected = self.selected
        g.game_over = self.game_over
        g.winner = self.winner
        g.message = self.message
        g.last_move = self.last_move
        return g

    def _find_king(self, color: str) -> Tuple[int, int]:
        target = color + "K"
        for r in range(BOARD_SIZE):
            for c in range(BOARD_SIZE):
                if self.board[r][c] == target:
                    return (r, c)
        raise ValueError("King not found")

    def _is_square_attacked(self, row: int, col: int, by_color: str) -> bool:
        pawn_dir = -1 if by_color == "w" else 1
        for dc in (-1, 1):
            rr, cc = row + pawn_dir, col + dc
            if self._in_bounds(rr, cc) and self.board[rr][cc] == by_color + "P":
                return True

        for dr, dc in [(-2,-1),(-2,1),(-1,-2),(-1,2),(1,-2),(1,2),(2,-1),(2,1)]:
            rr, cc = row + dr, col + dc
            if self._in_bounds(rr, cc) and self.board[rr][cc] == by_color + "N":
                return True

        for dr, dc in ((1,0),(-1,0),(0,1),(0,-1)):
            rr, cc = row + dr, col + dc
            while self._in_bounds(rr, cc):
                p = self.board[rr][cc]
                if p:
                    if self._color(p) == by_color and self._ptype(p) in ("R","Q"):
                        return True
                    break
                rr += dr; cc += dc

        for dr, dc in ((1,1),(1,-1),(-1,1),(-1,-1)):
            rr, cc = row + dr, col + dc
            while self._in_bounds(rr, cc):
                p = self.board[rr][cc]
                if p:
                    if self._color(p) == by_color and self._ptype(p) in ("B","Q"):
                        return True
                    break
                rr += dr; cc += dc

        for dr in (-1,0,1):
            for dc in (-1,0,1):
                if dr == 0 and dc == 0:
                    continue
                rr, cc = row + dr, col + dc
                if self._in_bounds(rr, cc) and self.board[rr][cc] == by_color + "K":
                    return True
        return False

    def _in_check_color(self, color: str) -> bool:
        kr, kc = self._find_king(color)
        return self._is_square_attacked(kr, kc, self._opponent(color))

    def _piece_moves(self, row: int, col: int) -> List[Move]:
        piece = self.board[row][col]
        if not piece:
            return []
        color = self._color(piece)
        ptype = self._ptype(piece)
        moves: List[Move] = []

        if ptype == "P":
            direction = -1 if color == "w" else 1
            start_row = 6 if color == "w" else 1
            promotion_row = 0 if color == "w" else 7

            one_step = row + direction
            if self._in_bounds(one_step, col) and not self.board[one_step][col]:
                if one_step == promotion_row:
                    for promo in ("Q", "R", "B", "N"):
                        moves.append(Move((row, col), (one_step, col), promotion=promo))
                else:
                    moves.append(Move((row, col), (one_step, col)))
                    two_step = row + 2 * direction
                    if row == start_row and not self.board[two_step][col]:
                        moves.append(Move((row, col), (two_step, col)))

            for dc in (-1, 1):
                rr, cc = row + direction, col + dc
                if not self._in_bounds(rr, cc):
                    continue
                target = self.board[rr][cc]
                if target and self._color(target) != color:
                    if rr == promotion_row:
                        for promo in ("Q", "R", "B", "N"):
                            moves.append(Move((row, col), (rr, cc), promotion=promo))
                    else:
                        moves.append(Move((row, col), (rr, cc)))

            if self.en_passant_target:
                epr, epc = self.en_passant_target
                if epr == row + direction and abs(epc - col) == 1:
                    moves.append(Move((row, col), (epr, epc), is_en_passant=True))

        elif ptype == "N":
            for dr, dc in [(-2,-1),(-2,1),(-1,-2),(-1,2),(1,-2),(1,2),(2,-1),(2,1)]:
                rr, cc = row + dr, col + dc
                if self._in_bounds(rr, cc):
                    t = self.board[rr][cc]
                    if not t or self._color(t) != color:
                        moves.append(Move((row, col), (rr, cc)))

        elif ptype in ("B", "R", "Q"):
            dirs = []
            if ptype in ("B", "Q"):
                dirs.extend([(1,1),(1,-1),(-1,1),(-1,-1)])
            if ptype in ("R", "Q"):
                dirs.extend([(1,0),(-1,0),(0,1),(0,-1)])
            for dr, dc in dirs:
                rr, cc = row + dr, col + dc
                while self._in_bounds(rr, cc):
                    t = self.board[rr][cc]
                    if not t:
                        moves.append(Move((row, col), (rr, cc)))
                    else:
                        if self._color(t) != color:
                            moves.append(Move((row, col), (rr, cc)))
                        break
                    rr += dr; cc += dc

        elif ptype == "K":
            for dr in (-1, 0, 1):
                for dc in (-1, 0, 1):
                    if dr == 0 and dc == 0:
                        continue
                    rr, cc = row + dr, col + dc
                    if self._in_bounds(rr, cc):
                        t = self.board[rr][cc]
                        if not t or self._color(t) != color:
                            moves.append(Move((row, col), (rr, cc)))

            back_rank = 7 if color == "w" else 0
            opp = self._opponent(color)
            if row == back_rank and col == 4:
                if self.castling_rights[color + "K"] and not self.board[back_rank][5] and not self.board[back_rank][6]:
                    if (not self._in_check_color(color)
                        and not self._is_square_attacked(back_rank, 5, opp)
                        and not self._is_square_attacked(back_rank, 6, opp)):
                        moves.append(Move((back_rank, 4), (back_rank, 6), is_castling=True))
                if self.castling_rights[color + "Q"] and not self.board[back_rank][1] and not self.board[back_rank][2] and not self.board[back_rank][3]:
                    if (not self._in_check_color(color)
                        and not self._is_square_attacked(back_rank, 3, opp)
                        and not self._is_square_attacked(back_rank, 2, opp)):
                        moves.append(Move((back_rank, 4), (back_rank, 2), is_castling=True))
        return moves

    def legal_moves_for(self, color: str) -> List[Move]:
        pseudo: List[Move] = []
        for r in range(BOARD_SIZE):
            for c in range(BOARD_SIZE):
                p = self.board[r][c]
                if p and self._color(p) == color:
                    pseudo.extend(self._piece_moves(r, c))
        legal: List[Move] = []
        for move in pseudo:
            snap = self._clone()
            snap._apply_move(move)
            if not snap._in_check_color(color):
                legal.append(move)
        return legal

    def _apply_move(self, move: Move) -> str:
        """Apply move and return captured piece (if any)."""
        sr, sc = move.start
        er, ec = move.end
        moving_piece = self.board[sr][sc]
        captured_piece = self.board[er][ec]

        self.board[sr][sc] = ""

        if move.is_en_passant:
            # The captured pawn is on the same row as the moving pawn, same col as destination
            self.board[sr][ec] = ""
            captured_piece = self._opponent(self._color(moving_piece)) + "P"

        if move.is_castling:
            if ec == 6:
                rook_s, rook_e = (sr, 7), (sr, 5)
            else:
                rook_s, rook_e = (sr, 0), (sr, 3)
            rook = self.board[rook_s[0]][rook_s[1]]
            self.board[rook_s[0]][rook_s[1]] = ""
            self.board[rook_e[0]][rook_e[1]] = rook

        final_piece = moving_piece
        if move.promotion is not None:
            final_piece = self._color(moving_piece) + str(move.promotion)
        self.board[er][ec] = final_piece

        # Castling rights
        if moving_piece == "wK":
            self.castling_rights["wK"] = False
            self.castling_rights["wQ"] = False
        elif moving_piece == "bK":
            self.castling_rights["bK"] = False
            self.castling_rights["bQ"] = False
        elif moving_piece == "wR":
            if (sr, sc) == (7, 0): self.castling_rights["wQ"] = False
            elif (sr, sc) == (7, 7): self.castling_rights["wK"] = False
        elif moving_piece == "bR":
            if (sr, sc) == (0, 0): self.castling_rights["bQ"] = False
            elif (sr, sc) == (0, 7): self.castling_rights["bK"] = False

        if captured_piece == "wR":
            if (er, ec) == (7, 0): self.castling_rights["wQ"] = False
            elif (er, ec) == (7, 7): self.castling_rights["wK"] = False
        elif captured_piece == "bR":
            if (er, ec) == (0, 0): self.castling_rights["bQ"] = False
            elif (er, ec) == (0, 7): self.castling_rights["bK"] = False

        # En passant target
        self.en_passant_target = None
        if self._ptype(moving_piece) == "P" and abs(er - sr) == 2:
            self.en_passant_target = ((sr + er) // 2, sc)

        self.turn = self._opponent(self.turn)
        return captured_piece

    def _insufficient_material(self) -> bool:
        pieces: Dict[str, List[str]] = {"w": [], "b": []}
        for r in range(BOARD_SIZE):
            for c in range(BOARD_SIZE):
                p = self.board[r][c]
                if p and self._ptype(p) != "K":
                    pieces[self._color(p)].append(self._ptype(p))
        wp, bp = pieces["w"], pieces["b"]
        if not wp and not bp:
            return True  # K vs K
        if not wp and bp == ["N"]:
            return True
        if not wp and bp == ["B"]:
            return True
        if not bp and wp == ["N"]:
            return True
        if not bp and wp == ["B"]:
            return True
        return False

    def make_move(self, move: Move) -> bool:
        if self.game_over:
            return False
        legal_moves = self.legal_moves_for(self.turn)
        if move not in legal_moves:
            return False

        # Save snapshot for undo
        self.state_history.append(self._snapshot())

        moving_piece = self.board[move.start[0]][move.start[1]]
        is_capture = bool(self.board[move.end[0]][move.end[1]]) or move.is_en_passant

        # Compute SAN before applying
        # Check if move results in check/mate
        test = self._clone()
        test._apply_move(move)
        opp = self._opponent(self.turn)
        check_after = test._in_check_color(opp)
        opp_moves = test.legal_moves_for(opp) if check_after else None
        is_mate = check_after and opp_moves is not None and len(opp_moves) == 0

        san = _move_to_san(self.board, move, legal_moves, check_after, is_mate)

        # Apply the move
        captured = self._apply_move(move)
        self.last_move = move
        self.selected = None

        # Track captured pieces
        if captured:
            if self._color(captured) == "b":
                self.captured_white.append(captured)
            else:
                self.captured_black.append(captured)

        # Halfmove clock
        if self._ptype(moving_piece) == "P" or is_capture:
            self.halfmove_clock = 0
        else:
            self.halfmove_clock += 1

        if self.turn == "w":
            self.fullmove_number += 1

        self.move_history.append(move)
        self.san_history.append(san)

        # Check game state
        side = self.turn
        side_moves = self.legal_moves_for(side)
        self.in_check = self._in_check_color(side)

        if not side_moves:
            self.game_over = True
            if self.in_check:
                self.winner = self._opponent(side)
                self.message = f"Checkmate! {'White' if self.winner == 'w' else 'Black'} wins!"
                sound_game_over()
            else:
                self.winner = None
                self.message = "Draw by stalemate"
                sound_game_over()
        elif self.halfmove_clock >= 100:
            self.game_over = True
            self.winner = None
            self.message = "Draw by 50-move rule"
            sound_game_over()
        elif self._insufficient_material():
            self.game_over = True
            self.winner = None
            self.message = "Draw — insufficient material"
            sound_game_over()
        else:
            if self.in_check:
                self.message = f"{'White' if side == 'w' else 'Black'} to move — Check!"
                sound_check()
            else:
                self.message = f"{'White' if side == 'w' else 'Black'} to move"
                if is_capture:
                    sound_capture()
                else:
                    sound_move()
        return True


# ══════════════════════════════════════════════════════════════════════
#  PROMOTION DIALOG
# ══════════════════════════════════════════════════════════════════════
class PromotionDialog:
    """Modal popup for pawn promotion choice."""
    def __init__(self, parent: tk.Misc, color: str) -> None:
        self.result: Optional[str] = None
        self.top = tk.Toplevel(parent)
        self.top.title("Promote pawn")
        self.top.configure(bg=PANEL_BG)
        self.top.resizable(False, False)
        self.top.grab_set()
        self.top.transient(parent)  # type: ignore[arg-type]

        tk.Label(
            self.top, text="♔ Choose promotion:", font=("Segoe UI", 14, "bold"),
            bg=PANEL_BG, fg=TEXT_PRIMARY
        ).pack(padx=20, pady=(16, 8))

        btn_frame = tk.Frame(self.top, bg=PANEL_BG)
        btn_frame.pack(padx=20, pady=(0, 16))

        for ptype in ("Q", "R", "B", "N"):
            symbol = PIECE_SYMBOLS[color + ptype]
            b = tk.Button(
                btn_frame, text=symbol, font=("Segoe UI Symbol", 32),
                width=2, height=1, bg=HEADER_BG, fg=TEXT_PRIMARY,
                activebackground=BTN_ACTIVE, activeforeground="#fff",
                relief="flat", bd=0,
                command=lambda p=ptype: self._pick(p),  # type: ignore[misc]
            )
            b.pack(side="left", padx=4)
            b.bind("<Enter>", lambda e, w=b: w.config(bg=BTN_HOVER))  # type: ignore[misc]
            b.bind("<Leave>", lambda e, w=b: w.config(bg=HEADER_BG))  # type: ignore[misc]

        # Center on parent
        self.top.update_idletasks()
        pw = parent.winfo_rootx() + parent.winfo_width() // 2
        ph = parent.winfo_rooty() + parent.winfo_height() // 2
        tw, th = self.top.winfo_width(), self.top.winfo_height()
        self.top.geometry(f"+{pw - tw // 2}+{ph - th // 2}")

        self.top.protocol("WM_DELETE_WINDOW", lambda: self._pick("Q"))
        parent.wait_window(self.top)

    def _pick(self, ptype: str) -> None:
        self.result = ptype
        self.top.destroy()


# ══════════════════════════════════════════════════════════════════════
#  CHESS CLOCK
# ══════════════════════════════════════════════════════════════════════
class ChessClock:
    """Dual countdown timer (seconds)."""
    def __init__(self, seconds: int = 600) -> None:
        self.initial = seconds
        self.white_time = float(seconds)
        self.black_time = float(seconds)
        self.running_for: Optional[str] = None
        self._after_id: Optional[str] = None
        self.on_timeout = None  # callback(color)

    def reset(self, seconds: int = 0) -> None:
        s = seconds or self.initial
        self.white_time = float(s)
        self.black_time = float(s)
        self.running_for = None

    def start(self, color: str) -> None:
        self.running_for = color

    def stop(self) -> None:
        self.running_for = None

    def switch(self) -> None:
        if self.running_for:
            self.running_for = "b" if self.running_for == "w" else "w"

    def tick(self, dt: float) -> Optional[str]:
        """Decrement clock, return color that timed out (or None)."""
        if not self.running_for:
            return None
        if self.running_for == "w":
            self.white_time = max(0.0, self.white_time - dt)
            if self.white_time <= 0:
                return "w"
        else:
            self.black_time = max(0.0, self.black_time - dt)
            if self.black_time <= 0:
                return "b"
        return None

    @staticmethod
    def format_time(seconds: float) -> str:
        m, s = divmod(int(seconds), 60)
        return f"{m:02d}:{s:02d}"


# ══════════════════════════════════════════════════════════════════════
#  UI
# ══════════════════════════════════════════════════════════════════════
class ChessUI:
    ANIM_DURATION = 150  # ms
    ANIM_STEPS = 10
    CLOCK_TICK = 100  # ms

    def __init__(self, root: tk.Tk) -> None:
        self.root = root
        self.root.title("♛ Chess — Enhanced Edition")
        self.root.configure(bg=WINDOW_BG)
        self.root.resizable(False, False)
        self.game = ChessGame()
        self.flipped = False
        self.animating = False

        # Clock (None = untimed)
        self.clock: Optional[ChessClock] = None
        self._clock_after: Optional[str] = None

        # ── Header ─────────────────────────────────────────────────
        header = tk.Frame(root, bg=HEADER_BG, height=56)
        header.pack(fill="x")
        header.pack_propagate(False)

        # Accent stripe at the very top
        accent_stripe = tk.Frame(root, bg=HEADER_ACCENT, height=3)
        accent_stripe.pack(fill="x", before=header)

        title_frame = tk.Frame(header, bg=HEADER_BG)
        title_frame.pack(side="left", padx=16)
        tk.Label(
            title_frame, text="♛", font=("Segoe UI Symbol", 22),
            bg=HEADER_BG, fg=HEADER_ACCENT
        ).pack(side="left", padx=(0, 6))
        tk.Label(
            title_frame, text="CHESS", font=("Segoe UI", 18, "bold"),
            bg=HEADER_BG, fg=TEXT_PRIMARY
        ).pack(side="left")
        tk.Label(
            title_frame, text="  ENHANCED", font=("Segoe UI", 9),
            bg=HEADER_BG, fg=TEXT_MUTED
        ).pack(side="left", pady=(6, 0))

        self.turn_dot = tk.Canvas(header, width=22, height=22, bg=HEADER_BG, highlightthickness=0)
        self.turn_dot.pack(side="left", padx=(12, 4))

        self.turn_label = tk.Label(
            header, text="White to move", font=("Segoe UI", 12, "bold"),
            bg=HEADER_BG, fg=LABEL_COLOR
        )
        self.turn_label.pack(side="left")

        # ── Main area (grid) ──────────────────────────────────────
        main_frame = tk.Frame(root, bg=WINDOW_BG)
        main_frame.pack(fill="both", expand=True, padx=6, pady=6)

        # Board column
        board_frame = tk.Frame(main_frame, bg=WINDOW_BG)
        board_frame.grid(row=0, column=0, sticky="n")

        canvas_w = BOARD_SIZE * SQUARE_SIZE + 2 * BOARD_MARGIN
        canvas_h = canvas_w
        self.canvas = tk.Canvas(
            board_frame, width=canvas_w, height=canvas_h,
            highlightthickness=0, bg=WINDOW_BG,
        )
        self.canvas.pack()
        self.canvas.bind("<Button-1>", self._on_click)
        self.canvas.bind("<Button-3>", self._on_right_click)

        # Sidebar column
        sidebar = tk.Frame(main_frame, bg=SIDEBAR_BG, width=240)
        sidebar.grid(row=0, column=1, sticky="ns", padx=(8, 0))
        sidebar.grid_propagate(False)

        # ── Timer section ──────────────────────────────────────────
        timer_frame = tk.Frame(sidebar, bg=SIDEBAR_BG)
        timer_frame.pack(fill="x", padx=8, pady=(8, 2))

        tk.Label(timer_frame, text="⏱ Timer", font=("Segoe UI", 10, "bold"),
                 bg=SIDEBAR_BG, fg=TEXT_MUTED).pack(anchor="w")

        timer_row = tk.Frame(timer_frame, bg=SIDEBAR_BG)
        timer_row.pack(fill="x", pady=2)

        self.timer_black_label = tk.Label(
            timer_row, text="● 10:00", font=("Consolas", 14, "bold"),
            bg=TIMER_BG, fg=TIMER_FG_SAFE, padx=8, pady=4, anchor="center"
        )
        self.timer_black_label.pack(fill="x", pady=(0, 2))

        self.timer_white_label = tk.Label(
            timer_row, text="○ 10:00", font=("Consolas", 14, "bold"),
            bg=TIMER_BG, fg=TIMER_FG_SAFE, padx=8, pady=4, anchor="center"
        )
        self.timer_white_label.pack(fill="x")

        # Timer control buttons
        tctrl = tk.Frame(timer_frame, bg=SIDEBAR_BG)
        tctrl.pack(fill="x", pady=(4, 0))
        for label, mins in [("5 min", 5), ("10 min", 10), ("Off", 0)]:
            b = tk.Button(
                tctrl, text=label, font=("Segoe UI", 9),
                bg=HEADER_BG, fg=BTN_FG, activebackground=BTN_ACTIVE,
                relief="flat", padx=6, pady=2,
                command=lambda m=mins: self._set_timer(m),  # type: ignore[misc]
            )
            b.pack(side="left", padx=2)
            b.bind("<Enter>", lambda e, w=b: w.config(bg=BTN_HOVER))  # type: ignore[misc]
            b.bind("<Leave>", lambda e, w=b: w.config(bg=HEADER_BG))  # type: ignore[misc]

        # ── Captured pieces ────────────────────────────────────────
        cap_frame = tk.Frame(sidebar, bg=SIDEBAR_BG)
        cap_frame.pack(fill="x", padx=8, pady=(8, 2))
        tk.Label(cap_frame, text="⚔ Captured", font=("Segoe UI", 10, "bold"),
                 bg=SIDEBAR_BG, fg=TEXT_MUTED).pack(anchor="w")

        self.captured_w_label = tk.Label(
            cap_frame, text="White: —", font=("Segoe UI Symbol", 12),
            bg=CAPTURED_BG, fg=TEXT_PRIMARY, anchor="w", padx=6, pady=3,
            wraplength=210, justify="left"
        )
        self.captured_w_label.pack(fill="x", pady=(2, 1))

        self.captured_b_label = tk.Label(
            cap_frame, text="Black: —", font=("Segoe UI Symbol", 12),
            bg=CAPTURED_BG, fg=TEXT_PRIMARY, anchor="w", padx=6, pady=3,
            wraplength=210, justify="left"
        )
        self.captured_b_label.pack(fill="x")

        # ── Move list ──────────────────────────────────────────────
        ml_frame = tk.Frame(sidebar, bg=SIDEBAR_BG)
        ml_frame.pack(fill="both", expand=True, padx=8, pady=(8, 2))
        tk.Label(ml_frame, text="📋 Moves", font=("Segoe UI", 10, "bold"),
                 bg=SIDEBAR_BG, fg=TEXT_MUTED).pack(anchor="w")

        ml_inner = tk.Frame(ml_frame, bg=MOVE_LIST_BG)
        ml_inner.pack(fill="both", expand=True, pady=2)

        self.move_list_text = tk.Text(
            ml_inner, font=("Consolas", 11), bg=MOVE_LIST_BG, fg=MOVE_LIST_FG,
            relief="flat", wrap="word", state="disabled", padx=8, pady=6,
            cursor="arrow", selectbackground=HEADER_BG,
            height=12, width=24,
        )
        scrollbar = tk.Scrollbar(ml_inner, command=self.move_list_text.yview, bg=SIDEBAR_BG, troughcolor=MOVE_LIST_BG)
        self.move_list_text.configure(yscrollcommand=scrollbar.set)
        scrollbar.pack(side="right", fill="y")
        self.move_list_text.pack(side="left", fill="both", expand=True)

        # ── Buttons ────────────────────────────────────────────────
        btn_frame = tk.Frame(sidebar, bg=SIDEBAR_BG)
        btn_frame.pack(fill="x", padx=8, pady=(4, 8))

        buttons = [
            ("🔄  New Game", self._new_game),
            ("↩  Undo", self._undo),
            ("🔃  Flip Board", self._flip_board),
        ]
        for text, cmd in buttons:
            b = tk.Button(
                btn_frame, text=text, command=cmd,  # type: ignore[arg-type]
                font=("Segoe UI", 11, "bold"), bg=BTN_BG, fg=BTN_FG,
                activebackground=BTN_ACTIVE, activeforeground="#fff",
                relief="flat", padx=10, pady=7, anchor="w",
            )
            b.pack(fill="x", pady=2)
            b.bind("<Enter>", lambda e, w=b: w.config(bg=BTN_HOVER))  # type: ignore[misc]
            b.bind("<Leave>", lambda e, w=b: w.config(bg=BTN_BG))  # type: ignore[misc]

        # ── Status bar ─────────────────────────────────────────────
        self.status_var = tk.StringVar(value=self.game.message)
        status = tk.Label(
            root, textvariable=self.status_var,
            font=("Segoe UI", 12), pady=6,
            bg=PANEL_BG, fg=TEXT_PRIMARY,
        )
        status.pack(fill="x")

        # ── Keyboard bindings ──────────────────────────────────────
        root.bind("<Control-z>", lambda e: self._undo())

        # ── Initial draw ───────────────────────────────────────────
        self._draw_board()
        self._update_sidebar()
        self._update_turn_indicator()

    # ── Timer control ──────────────────────────────────────────────
    def _set_timer(self, minutes: int) -> None:
        if self._clock_after is not None:
            self.root.after_cancel(self._clock_after)  # type: ignore[arg-type]
            self._clock_after = None
        if minutes == 0:
            self.clock = None
            self.timer_white_label.config(text="○ —:—", fg=TEXT_MUTED)
            self.timer_black_label.config(text="● —:—", fg=TEXT_MUTED)
        else:
            self.clock = ChessClock(minutes * 60)
            self._update_timer_display()
        self._new_game()

    def _start_clock(self) -> None:
        if self.clock is not None and not self._clock_after:
            self.clock.start(self.game.turn)
            self._tick_clock()

    def _tick_clock(self) -> None:
        if not self.clock or self.game.game_over:
            return
        dt = self.CLOCK_TICK / 1000.0
        timed_out = self.clock.tick(dt)
        self._update_timer_display()
        if timed_out:
            self.game.game_over = True
            loser = "White" if timed_out == "w" else "Black"
            winner = "Black" if timed_out == "w" else "White"
            self.game.message = f"Time's up! {winner} wins on time!"
            self.game.winner = "b" if timed_out == "w" else "w"
            self.status_var.set(self.game.message)
            self._update_turn_indicator()
            sound_game_over()
            return
        self._clock_after = self.root.after(self.CLOCK_TICK, self._tick_clock)  # type: ignore[arg-type]

    def _update_timer_display(self) -> None:
        if self.clock is None:
            return
        wt = self.clock.format_time(self.clock.white_time)
        bt = self.clock.format_time(self.clock.black_time)

        wfg = TIMER_FG if self.clock.white_time < 60 else TIMER_FG_SAFE
        bfg = TIMER_FG if self.clock.black_time < 60 else TIMER_FG_SAFE

        self.timer_white_label.config(text=f"○ {wt}", fg=wfg)
        self.timer_black_label.config(text=f"● {bt}", fg=bfg)

    # ── Game actions ───────────────────────────────────────────────
    def _new_game(self) -> None:
        self.game = ChessGame()
        self.animating = False
        if self.clock is not None:
            self.clock.reset()
        if self._clock_after is not None:
            self.root.after_cancel(self._clock_after)  # type: ignore[arg-type]
            self._clock_after = None
        self.status_var.set(self.game.message)
        self._draw_board()
        self._update_sidebar()
        self._update_turn_indicator()
        if self.clock:
            self._update_timer_display()

    def _undo(self) -> None:
        if self.animating:
            return
        if self.game.undo():
            if self.clock:
                self.clock.switch()
            self.status_var.set(self.game.message)
            self._draw_board()
            self._update_sidebar()
            self._update_turn_indicator()

    def _flip_board(self) -> None:
        self.flipped = not self.flipped
        self._draw_board()

    # ── Coordinate helpers ─────────────────────────────────────────
    def _view_rc(self, r: int, c: int) -> Tuple[int, int]:
        """Board row/col → visual row/col (accounts for flip)."""
        if self.flipped:
            return (BOARD_SIZE - 1 - r, BOARD_SIZE - 1 - c)
        return (r, c)

    def _square_to_xy(self, row: int, col: int) -> Tuple[int, int, int, int]:
        vr, vc = self._view_rc(row, col)
        x1 = BOARD_MARGIN + vc * SQUARE_SIZE
        y1 = BOARD_MARGIN + vr * SQUARE_SIZE
        return x1, y1, x1 + SQUARE_SIZE, y1 + SQUARE_SIZE

    def _xy_to_square(self, x: int, y: int) -> Tuple[int, int]:
        vc = (x - BOARD_MARGIN) // SQUARE_SIZE
        vr = (y - BOARD_MARGIN) // SQUARE_SIZE
        if self.flipped:
            return (BOARD_SIZE - 1 - vr, BOARD_SIZE - 1 - vc)
        return (vr, vc)

    def _moves_from_selected(self) -> List[Move]:
        if self.game.selected is None:
            return []
        sr, sc = self.game.selected
        return [m for m in self.game.legal_moves_for(self.game.turn) if m.start == (sr, sc)]

    # ── Click handlers ─────────────────────────────────────────────
    def _on_right_click(self, event: tk.Event) -> None:
        self.game.selected = None
        self._draw_board()

    def _on_click(self, event: tk.Event) -> None:
        if self.game.game_over or self.animating:
            return

        row, col = self._xy_to_square(event.x, event.y)
        if not self.game._in_bounds(row, col):
            return

        piece = self.game.board[row][col]

        if self.game.selected is None:
            if piece and self.game._color(piece) == self.game.turn:
                self.game.selected = (row, col)
        else:
            selected_moves = self._moves_from_selected()
            chosen = [m for m in selected_moves if m.end == (row, col)]

            if chosen:
                move = chosen[0]
                # Promotion picker
                if len(chosen) > 1 and any(m.promotion for m in chosen):
                    color = self.game.turn
                    dlg = PromotionDialog(self.root, color)
                    pick = dlg.result or "Q"
                    move = next((m for m in chosen if m.promotion == pick), chosen[0])

                self._animate_and_move(move)
            else:
                if piece and self.game._color(piece) == self.game.turn:
                    self.game.selected = (row, col)
                else:
                    self.game.selected = None

        self._draw_board()

    # ── Animation ──────────────────────────────────────────────────
    def _animate_and_move(self, move: Move) -> None:
        """Smoothly slide the piece, then apply the move."""
        sr, sc = move.start
        er, ec = move.end

        sx1, sy1, _, _ = self._square_to_xy(sr, sc)
        ex1, ey1, _, _ = self._square_to_xy(er, ec)

        sx = sx1 + SQUARE_SIZE / 2
        sy = sy1 + SQUARE_SIZE / 2
        ex = ex1 + SQUARE_SIZE / 2
        ey = ey1 + SQUARE_SIZE / 2

        piece = self.game.board[sr][sc]
        if not piece:
            self.game.make_move(move)
            return

        self.animating = True
        self.game.selected = None

        # Draw board without the moving piece
        original = self.game.board[sr][sc]
        self.game.board[sr][sc] = ""
        self._draw_board()
        self.game.board[sr][sc] = original

        fg = WHITE_PIECE_FG if self.game._color(piece) == "w" else BLACK_PIECE_FG
        symbol = PIECE_SYMBOLS[piece]

        step = 0
        total = self.ANIM_STEPS
        delay = self.ANIM_DURATION // total

        shadow_id = self.canvas.create_text(0, 0, text=symbol, fill="#000000", font=PIECE_FONT)
        piece_id = self.canvas.create_text(0, 0, text=symbol, fill=fg, font=PIECE_FONT)

        def _step():  # type: ignore[return]
            nonlocal step
            t = step / total
            # Ease-out cubic
            t2 = 1 - (1 - t) ** 3
            cx = sx + (ex - sx) * t2
            cy = sy + (ey - sy) * t2
            self.canvas.coords(shadow_id, cx + 1, cy + 2)
            self.canvas.coords(piece_id, cx, cy)
            step += 1
            if step <= total:
                self.root.after(delay, _step)
            else:
                self.canvas.delete(shadow_id)
                self.canvas.delete(piece_id)
                self.animating = False
                self.game.make_move(move)
                # Start clock on first move
                if self.clock and len(self.game.move_history) == 1:
                    self._start_clock()
                elif self.clock:
                    self.clock.switch()
                self.status_var.set(self.game.message)
                self._draw_board()
                self._update_sidebar()
                self._update_turn_indicator()

        _step()

    # ── Sidebar updates ────────────────────────────────────────────
    def _update_turn_indicator(self) -> None:
        self.turn_dot.delete("all")
        if self.game.turn == "w":
            self.turn_dot.create_oval(3, 3, 19, 19, fill="#f0f0f0", outline="#c0a060", width=2)
        else:
            self.turn_dot.create_oval(3, 3, 19, 19, fill="#2a2a2a", outline="#555", width=2)
        side = "White" if self.game.turn == "w" else "Black"
        suffix = "  ⚡ CHECK" if self.game.in_check else ""
        if self.game.game_over:
            self.turn_label.config(text=self.game.message, fg=HEADER_ACCENT)
        else:
            self.turn_label.config(text=f"{side} to move{suffix}", fg=LABEL_COLOR)

    def _update_sidebar(self) -> None:
        # Captured pieces
        def _cap_text(pieces: List[str]) -> str:
            if not pieces:
                return "—"
            sorted_p = sorted(pieces, key=lambda p: PIECE_VALUES.get(p[1], 0), reverse=True)
            return " ".join(PIECE_SYMBOLS.get(p, "?") for p in sorted_p)

        score_diff = sum(PIECE_VALUES.get(p[1], 0) for p in self.game.captured_white) - \
                     sum(PIECE_VALUES.get(p[1], 0) for p in self.game.captured_black)

        w_extra = f"  (+{score_diff})" if score_diff > 0 else ""
        b_extra = f"  (+{-score_diff})" if score_diff < 0 else ""

        self.captured_w_label.config(text=f"White: {_cap_text(self.game.captured_white)}{w_extra}")
        self.captured_b_label.config(text=f"Black: {_cap_text(self.game.captured_black)}{b_extra}")

        # Move list
        self.move_list_text.config(state="normal")
        self.move_list_text.delete("1.0", "end")
        sans = self.game.san_history
        lines = []
        for i in range(0, len(sans), 2):
            move_num = i // 2 + 1
            white_move = sans[i]
            black_move = sans[i + 1] if i + 1 < len(sans) else ""
            lines.append(f"{move_num:>3}. {white_move:<8} {black_move}")
        self.move_list_text.insert("1.0", "\n".join(lines))
        self.move_list_text.config(state="disabled")
        self.move_list_text.see("end")

    # ── Board drawing ──────────────────────────────────────────────
    def _draw_board(self) -> None:
        self.canvas.delete("all")
        selected = self.game.selected
        move_hints = {m.end: m for m in self._moves_from_selected()}
        last_from = self.game.last_move.start if self.game.last_move else None  # type: ignore[union-attr]
        last_to = self.game.last_move.end if self.game.last_move else None  # type: ignore[union-attr]

        board_px = BOARD_SIZE * SQUARE_SIZE
        bx1, by1 = BOARD_MARGIN, BOARD_MARGIN
        bx2, by2 = bx1 + board_px, by1 + board_px

        # ── Board frame: outer shadow + beveled edge ──
        # Outer shadow
        self.canvas.create_rectangle(bx1 - 10, by1 - 10, bx2 + 10, by2 + 10,
                                     fill="#050510", outline="")
        # Outer edge
        self.canvas.create_rectangle(bx1 - 8, by1 - 8, bx2 + 8, by2 + 8,
                                     fill=BOARD_EDGE, outline="")
        # Inner bevel
        self.canvas.create_rectangle(bx1 - 3, by1 - 3, bx2 + 3, by2 + 3,
                                     fill=BOARD_EDGE_INNER, outline="")

        # File & rank labels
        files = list("abcdefgh")
        ranks = list("87654321")
        if self.flipped:
            files = list(reversed(files))
            ranks = list(reversed(ranks))

        for i, fl in enumerate(files):
            x = BOARD_MARGIN + i * SQUARE_SIZE + SQUARE_SIZE / 2
            self.canvas.create_text(x, BOARD_MARGIN - 20, text=fl.upper(),
                                   fill=LABEL_COLOR, font=("Segoe UI", 11, "bold"))
            self.canvas.create_text(x, by2 + 20, text=fl.upper(),
                                   fill=LABEL_COLOR, font=("Segoe UI", 11, "bold"))

        for i, rk in enumerate(ranks):
            y = BOARD_MARGIN + i * SQUARE_SIZE + SQUARE_SIZE / 2
            self.canvas.create_text(BOARD_MARGIN - 20, y, text=rk,
                                   fill=LABEL_COLOR, font=("Segoe UI", 11, "bold"))
            self.canvas.create_text(bx2 + 20, y, text=rk,
                                   fill=LABEL_COLOR, font=("Segoe UI", 11, "bold"))

        # Find king in check
        king_check_pos = None
        if self.game.in_check and not self.game.game_over:
            king_check_pos = self.game._find_king(self.game.turn)

        for r in range(BOARD_SIZE):
            for c in range(BOARD_SIZE):
                x1, y1, x2, y2 = self._square_to_xy(r, c)
                cx_sq = x1 + SQUARE_SIZE // 2
                cy_sq = y1 + SQUARE_SIZE // 2

                # Square color
                is_light = (r + c) % 2 == 0
                if (r, c) == last_from or (r, c) == last_to:
                    sq_color = LAST_MOVE_LIGHT if is_light else LAST_MOVE_DARK
                else:
                    sq_color = LIGHT_COLOR if is_light else DARK_COLOR

                self.canvas.create_rectangle(x1, y1, x2, y2, fill=sq_color, outline="")

                # ── Check highlight (layered red glow) ──
                if king_check_pos == (r, c):
                    # Outer glow ring
                    self.canvas.create_rectangle(
                        x1 + 1, y1 + 1, x2 - 1, y2 - 1,
                        fill="", outline=CHECK_GLOW_2, width=5,
                    )
                    # Inner glow ring
                    self.canvas.create_rectangle(
                        x1 + 5, y1 + 5, x2 - 5, y2 - 5,
                        fill="", outline=CHECK_GLOW_1, width=3,
                    )

                # ── Selection highlight ──
                if selected == (r, c):
                    self.canvas.create_rectangle(
                        x1 + 1, y1 + 1, x2 - 1, y2 - 1,
                        outline=SELECTED_COLOR, width=4,
                    )

                # ── Move hints ──
                if (r, c) in move_hints:
                    target_piece = self.game.board[r][c]
                    hint_move = move_hints[(r, c)]  # type: ignore[index]
                    if target_piece or hint_move.is_en_passant:
                        # Capture: thick ring with triangular corners
                        inset = 4
                        self.canvas.create_oval(
                            x1 + inset, y1 + inset, x2 - inset, y2 - inset,
                            fill="", outline=CAPTURE_HINT_COLOR, width=4,
                        )
                    else:
                        # Move: filled circle
                        rad = SQUARE_SIZE * 0.16
                        self.canvas.create_oval(
                            cx_sq - rad, cy_sq - rad, cx_sq + rad, cy_sq + rad,
                            fill=MOVE_HINT_COLOR, outline="",
                        )

                # ── Piece rendering (3-layer: shadow, outline, face) ──
                piece = self.game.board[r][c]
                if piece:
                    sym = PIECE_SYMBOLS[piece]
                    is_white = self.game._color(piece) == "w"

                    # Layer 1: drop shadow
                    self.canvas.create_text(
                        cx_sq + PIECE_SHADOW_OFFSET,
                        cy_sq + PIECE_SHADOW_OFFSET + 1,
                        text=sym, fill="#000000", font=PIECE_FONT,
                    )
                    # Layer 2: main piece
                    fg = WHITE_PIECE_FG if is_white else BLACK_PIECE_FG
                    self.canvas.create_text(
                        cx_sq, cy_sq, text=sym, fill=fg, font=PIECE_FONT,
                    )

                # ── Small coordinate in corner (lichess style) ──
                if c == 0 or (self.flipped and c == 7):
                    rk_label = ranks[self._view_rc(r, c)[0]]  # type: ignore[index]
                    label_color = DARK_COLOR if is_light else LIGHT_COLOR
                    self.canvas.create_text(
                        x1 + 5, y1 + 7, text=rk_label, anchor="nw",
                        fill=label_color, font=("Segoe UI", 8, "bold"),
                    )
                if r == 7 or (self.flipped and r == 0):
                    fl_label = files[self._view_rc(r, c)[1]]  # type: ignore[index]
                    label_color = DARK_COLOR if is_light else LIGHT_COLOR
                    self.canvas.create_text(
                        x2 - 5, y2 - 4, text=fl_label, anchor="se",
                        fill=label_color, font=("Segoe UI", 8, "bold"),
                    )


# ══════════════════════════════════════════════════════════════════════
#  ENTRY POINT
# ══════════════════════════════════════════════════════════════════════
def main() -> None:
    root = tk.Tk()
    ChessUI(root)
    root.mainloop()


if __name__ == "__main__":
    main()
