import Init

/-!
A deterministic certificate for the unscaled Taylor product in Abernathy (b).
@rdrd111 with OpenAI Codex. The application and coefficient conventions are
from @0thomas, notes 17917, 18088 and 18259. This file is self-contained.
-/
namespace AASDiag
def slot (a b c d : Nat) := (a+b+c+d)*125 + a*25 + b*5 + c

theorem slot_add (a b c d e f g h : Nat) :
    slot (a+e) (b+f) (c+g) (d+h) = slot a b c d + slot e f g h := by
  unfold slot
  omega

theorem retained {a b c d : Nat} :
    slot a b c d < 601 ↔ a+b+c+d ≤ 4 := by
  unfold slot
  omega

theorem unique_slot {a b c d e f g h : Nat}
    (l : a+b+c+d ≤ 4) (r : e+f+g+h ≤ 4)
    (eq : slot a b c d = slot e f g h) :
    a = e ∧ b = f ∧ c = g ∧ d = h := by
  unfold slot at eq
  have t : a+b+c+d = e+f+g+h := by omega
  have u : a = e := by omega
  have v : b = f := by omega
  omega

namespace Sparse

structure Exp where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def Exp.idx (u : Exp) := slot u.a u.b u.c u.d
def Exp.deg (u : Exp) := u.a + u.b + u.c + u.d
def Exp.add (u v : Exp) : Exp := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩

theorem idx_add (u v : Exp) : (u.add v).idx = u.idx + v.idx :=
  slot_add _ _ _ _ _ _ _ _

theorem below (u : Exp) : u.idx < 601 ↔ u.deg ≤ 4 := retained

theorem hit {u : Exp} (h : u.deg ≤ 4) (v : Exp) : v.idx = u.idx ↔ v = u := by
  constructor
  · intro eq
    have hv := (below v).mp (eq.symm ▸ (below u).mpr h : v.idx < 601)
    obtain ⟨a,b,c,d⟩ := unique_slot hv h eq
    cases v; cases u; simp_all
  · intro e; rw [e]

structure Term where
  e : Exp
  v : Int

abbrev Poly := List Term

def norm : Poly → Nat
  | [] => 0
  | x :: xs => x.v.natAbs + norm xs

/-- Ordinary multivariate coefficient, summing duplicate entries. -/
def coeff (u : Exp) : Poly → Int
  | [] => 0
  | x :: xs => (if x.e = u then x.v else 0) + coeff u xs

def digit (i : Nat) : Poly → Int
  | [] => 0
  | x :: xs => (if x.e.idx = i then x.v else 0) + digit i xs

theorem digit_eq {u : Exp} (h : u.deg ≤ 4) (p : Poly) :
    digit u.idx p = coeff u p := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp only [digit,coeff,hit h x.e,ih]

theorem digit_le (i : Nat) (p : Poly) : (digit i p).natAbs ≤ norm p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [digit,norm]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add _ ih
    split <;> simp

/-- The suffix of the evaluation starting at digit i, ignoring earlier terms. -/
def suffix (B : Int) (i : Nat) : Poly → Int
  | [] => 0
  | x :: xs => (if i ≤ x.e.idx then x.v * B^(x.e.idx-i) else 0) + suffix B i xs

theorem peel (B : Int) (i : Nat) (p : Poly) :
    suffix B i p = digit i p + B * suffix B (i+1) p := by
  induction p with
  | nil => simp [suffix,digit]
  | cons x xs ih =>
    have step : (if i ≤ x.e.idx then x.v * B^(x.e.idx-i) else 0) =
        (if x.e.idx = i then x.v else 0) +
        B * (if i+1 ≤ x.e.idx then x.v * B^(x.e.idx-(i+1)) else 0) := by
      by_cases h : x.e.idx = i
      · simp [h, show ¬ i+1 ≤ i by omega]
      by_cases t : i < x.e.idx
      · rw [if_pos (by omega),if_neg h,if_pos (by omega),
            show x.e.idx-i = (x.e.idx-(i+1)).succ by omega, Int.pow_succ,
            Int.zero_add, ← Int.mul_assoc, Int.mul_comm _ B]
      · simp [h, show ¬ i ≤ x.e.idx by omega, show ¬ i+1 ≤ x.e.idx by omega]
    rw [suffix, digit, suffix, step, ih, Int.mul_add]
    omega

/-- Divisibility exposes successive digits even for negative coefficients. -/
theorem equal_digits (B : Int) (nz : B ≠ 0) (p q : Poly)
    (small : norm p + norm q < B.natAbs) (n i : Nat)
    (eq : B^n ∣ suffix B i p - suffix B i q)
    (j : Nat) (lo : i ≤ j) (hi : j < i+n) :
    digit j p = digit j q := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Int.pow_succ, Int.mul_comm, peel B i p, peel B i q] at eq
    have rearrange (a b c d : Int) :
        a+B*b-(c+B*d) = a-c+B*(b-d) := by rw [Int.mul_sub]; omega
    rw [rearrange] at eq
    have hd := Int.dvd_trans (Int.dvd_mul_right B (B^n)) eq
    have hd' := Int.dvd_sub hd (Int.dvd_mul_right B (suffix B (i+1) p - suffix B (i+1) q))
    rw [Int.add_sub_cancel] at hd'
    have hh := Nat.lt_of_le_of_lt (Nat.le_trans (Int.natAbs_sub_le (digit i p) (digit i q))
      (Nat.add_le_add (digit_le i p) (digit_le i q))) small
    have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' hh
    by_cases h : i = j
    · subst j; omega
    rw [zero,Int.zero_add] at eq
    exact ih (i+1) (Int.dvd_of_mul_dvd_mul_left nz eq) (by omega) (by omega)

def timesTerm (x y : Term) : Term := ⟨x.e.add y.e, x.v * y.v⟩

def times : Poly → Poly → Poly
  | [], _ => []
  | x :: xs, ys => ys.map (timesTerm x) ++ times xs ys

theorem norm_append (p q : Poly) : norm (p ++ q) = norm p + norm q := by
  induction p with
  | nil => simp [norm]
  | cons x xs ih => simp only [List.cons_append,norm,ih,Nat.add_assoc]

theorem norm_map (x : Term) (q : Poly) :
    norm (q.map (timesTerm x)) = x.v.natAbs * norm q := by
  induction q with
  | nil => simp [norm]
  | cons y ys ih => simp only [List.map,norm,ih,timesTerm,Int.natAbs_mul,Nat.mul_add]

theorem norm_times (p q : Poly) : norm (times p q) = norm p * norm q := by
  induction p with
  | nil => simp [times,norm]
  | cons x xs ih => rw [times,norm_append,norm_map,ih,norm,Nat.add_mul]

theorem suffix_append (B : Int) (p q : Poly) :
    suffix B 0 (p ++ q) = suffix B 0 p + suffix B 0 q := by
  induction p with
  | nil => simp [suffix]
  | cons x xs ih => rw [List.cons_append,suffix,suffix,ih,Int.add_assoc]

theorem coeff_factor (B x y : Int) (i j : Nat) :
    x*y*B^(i+j) = x*B^i * (y*B^j) := by
  rw [Int.pow_add, ← Int.mul_assoc, Int.mul_right_comm x y, Int.mul_assoc (x*B^i)]

theorem suffix_map (B : Int) (x : Term) (q : Poly) :
    suffix B 0 (q.map (timesTerm x)) = x.v * B^x.e.idx * suffix B 0 q := by
  induction q with
  | nil => simp [suffix]
  | cons y ys ih =>
    simp only [List.map,suffix, Nat.zero_le, if_true, Nat.sub_zero, ih, timesTerm,
      idx_add, coeff_factor, Int.mul_add]

theorem suffix_times (B : Int) (p q : Poly) :
    suffix B 0 (times p q) = suffix B 0 p * suffix B 0 q := by
  induction p with
  | nil => simp [times,suffix]
  | cons x xs ih =>
    rw [times,suffix_append,suffix_map,ih,suffix]
    simp only [Nat.zero_le, if_true, Nat.sub_zero, Int.add_mul]

/-- Lift a coefficient by 125 bits per slot. Using a natural shift avoids
    evaluating a large power by recursion on signed integers. -/
def unitAt (i : Nat) : Int := Int.ofNat (Nat.shiftLeft 1 (125*i))

theorem unitAt_eq (i : Nat) : unitAt i = ((2:Int)^125)^i := by
  change ((1 <<< (125*i) : Nat) : Int) = _
  rw [Nat.shiftLeft_eq,Nat.one_mul,Int.natCast_pow,Int.pow_mul]
  rfl

def pack : Poly → Int
  | [] => 0
  | x :: xs => x.v * unitAt x.e.idx + pack xs

theorem pack_eq (p : Poly) : pack p = suffix (2^125) 0 p := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp only [pack,suffix,unitAt_eq,Nat.zero_le,if_true,Nat.sub_zero,ih]

/-- One congruence for the entire truncated product, plus a no-carry test. -/
def verify (p q w : Poly) : Bool :=
  decide (norm p * norm q + norm w < 2^125) &&
  decide ((pack p * pack q - pack w) % unitAt 601 = 0)

theorem verify_sound (p q w : Poly) (h : verify p q w = true)
    (u : Exp) (hu : u.deg ≤ 4) :
    coeff u (times p q) = coeff u w := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨small, eq⟩ := h
  rw [pack_eq,pack_eq,pack_eq,←suffix_times,unitAt_eq] at eq
  have sm : norm (times p q) + norm w < ((2:Int)^125).natAbs := by
    rw [norm_times]
    exact small
  have r := equal_digits (2^125) (by decide) (times p q) w sm 601 0
    (Int.dvd_of_emod_eq_zero eq) u.idx (Nat.zero_le _) ((below u).mpr hu)
  rwa [digit_eq hu, digit_eq hu] at r

#print axioms verify_sound
end Sparse
end AASDiag
