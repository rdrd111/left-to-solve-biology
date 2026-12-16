import AbernathyEntry

/-!
Directed arithmetic on nonnegative endpoints for the two entry sections.
A bound n represents n / 10^12. All numerical operations are on natural
numbers. Truncated subtraction is used only with a real order proof.
Division requires a positive integer lower endpoint. No floating-point
implementation is trusted by this file.
-/
namespace AGlob.Entry
set_option autoImplicit false
set_option maxHeartbeats 1500000

def S : ℕ := 1000000000000
theorem Spos : (0:ℝ) < S := by norm_num [S]

structure B where
  l : ℕ
  h : ℕ
deriving Repr

namespace B
def pt (a : ℕ) : B := ⟨a,a⟩
def nat (a : ℕ) : B := pt (a*S)
def add (a b : B) : B := ⟨a.l+b.l,a.h+b.h⟩
def sub (a b : B) : B := ⟨a.l-b.h,a.h-b.l⟩
def mul (a b : B) : B := ⟨a.l*b.l/S,a.h*b.h/S+1⟩
def div (a b : B) : B := ⟨a.l*S/b.h,a.h*S/b.l+1⟩
def lt (a b : B) : Bool := decide (a.h < b.l)
def pos (a : B) : Bool := decide (0 < a.l)
def holds (a : B) (x : ℝ) : Prop := (a.l:ℝ) ≤ x*S ∧ x*S ≤ a.h

variable {a b : B} {x y : ℝ}

theorem holds.nn (h : a.holds x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h.1) Spos
theorem holds.pos (h : a.holds x) (p : a.pos = true) : 0 < x := by
  have z : (0:ℝ) < a.l := Nat.cast_pos.mpr (of_decide_eq_true p)
  exact pos_of_mul_pos_left (z.trans_le h.1) Spos.le
theorem holds.lt (h : a.holds x) (k : b.holds y) (e : a.lt b = true) : x < y := by
  have c : (a.h:ℝ) < b.l := Nat.cast_lt.mpr (of_decide_eq_true e)
  exact (mul_lt_mul_iff_left₀ Spos).mp (h.2.trans_lt (c.trans_le k.1))
theorem holds.nat (n : ℕ) : (B.nat n).holds n := by simp [B.nat,pt,holds]
theorem holds.add (h : a.holds x) (k : b.holds y) : (a.add b).holds (x+y) := by
  simp only [holds,B.add,Nat.cast_add,add_mul]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩
theorem holds.sub (h : a.holds x) (k : b.holds y) (p : y ≤ x) :
    (a.sub b).holds (x-y) := by
  simp only [holds,B.sub,sub_mul]
  constructor
  · rcases le_total b.h a.l with e|e
    · rw [Nat.cast_sub e]
      exact sub_le_sub h.1 k.2
    · rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right p Spos.le)
  · have e : b.l ≤ a.h := Nat.cast_le (α:=ℝ) |>.mp
      (k.1.trans ((mul_le_mul_of_nonneg_right p Spos.le).trans h.2))
    rw [Nat.cast_sub e]
    exact sub_le_sub h.2 k.1

theorem down (n m : ℕ) : ((n/m:ℕ):ℝ)*m ≤ n := by
  exact_mod_cast Nat.div_mul_le_self n m
theorem up (n m : ℕ) (p : 0 < m) : (n:ℝ) ≤ ((n/m+1:ℕ):ℝ)*m := by
  exact_mod_cast (Nat.lt_mul_div_succ n p).le.trans_eq (Nat.mul_comm _ _)

theorem holds.mul (h : a.holds x) (k : b.holds y) :
    (a.mul b).holds (x*y) := by
  have lo := down (a.l*b.l) S
  have hi := up (a.h*b.h) S (by decide)
  rw [Nat.cast_mul] at lo hi
  have m : x*S*(y*S) = x*y*S*S := by ring
  constructor
  · apply le_of_mul_le_mul_right _ Spos
    rw [← m]
    exact lo.trans (mul_le_mul h.1 k.1 (Nat.cast_nonneg _) (mul_nonneg h.nn Spos.le))
  · apply le_of_mul_le_mul_right _ Spos
    rw [← m]
    exact (mul_le_mul h.2 k.2 (mul_nonneg k.nn Spos.le) (Nat.cast_nonneg _)).trans hi

theorem holds.div (h : a.holds x) (k : b.holds y) (p : b.pos = true) :
    (a.div b).holds (x/y) := by
  have yp := k.pos p
  have lo := down (a.l*S) b.h
  have hi := up (a.h*S) b.l (of_decide_eq_true p)
  rw [Nat.cast_mul] at lo hi
  have m : x/y*S*(y*S) = x*S*S := by field_simp
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos yp Spos)
    rw [m]
    exact (mul_le_mul_of_nonneg_left k.2 (Nat.cast_nonneg _)).trans
      (lo.trans (mul_le_mul_of_nonneg_right h.1 Spos.le))
  · apply le_of_mul_le_mul_right _ (mul_pos yp Spos)
    rw [m]
    exact (mul_le_mul_of_nonneg_right h.2 Spos.le).trans
      (hi.trans (mul_le_mul_of_nonneg_left k.1 (Nat.cast_nonneg _)))

def mid (a : B) : ℕ := (a.l+a.h)/2
def left (a : B) : B := ⟨a.l,a.mid⟩
def right (a : B) : B := ⟨a.mid,a.h⟩
theorem holds.split (h : a.holds x) : a.left.holds x ∨ a.right.holds x := by
  rcases le_total (x*S) (a.mid:ℝ) with e|e
  · exact .inl ⟨h.1,e⟩
  · exact .inr ⟨e,h.2⟩
end B
def iD : B := ⟨3225810000000,3225810000000⟩
theorem cD : iD.holds (dd) := by norm_num [B.holds,iD,S,dd]
def iE : B := ⟨1129030000000,1129030000000⟩
theorem cE : iE.holds (ee) := by norm_num [B.holds,iE,S,ee]
def iF : B := ⟨7419350000000,7419350000000⟩
theorem cF : iF.holds (ff) := by norm_num [B.holds,iF,S,ff]
def iG : B := ⟨13106588182387,13106588182388⟩
theorem cG : iG.holds (gg) := by norm_num [B.holds,iG,S,gg,dd,ff]
def iK : B := ⟨83141624,83141625⟩
theorem cK : iK.holds (kk) := by norm_num [B.holds,iK,S,kk,ee]
def iM : B := ⟨1089703029,1089703030⟩
theorem cM : iM.holds (mm) := by norm_num [B.holds,iM,S,mm,kk,gg,dd,ee,ff]
def iO : B := ⟨1000000000000,1000000000000⟩
theorem cO : iO.holds (1) := by norm_num [B.holds,iO,S]
def iN : B := ⟨90000000000,90000000000⟩
theorem cN : iN.holds (0.09) := by norm_num [B.holds,iN,S]
def iY : B := ⟨125000000000,125000000000⟩
theorem cY : iY.holds (1/8) := by norm_num [B.holds,iY,S]
def iT : B := ⟨1650000000000,1650000000000⟩
theorem cT : iT.holds (1.65) := by norm_num [B.holds,iT,S]
def iR : B := ⟨310000000000,310000000000⟩
theorem cR : iR.holds (0.31) := by norm_num [B.holds,iR,S]
def iA : B := ⟨1750000000000,1750000000000⟩
theorem cA : iA.holds (1.75) := by norm_num [B.holds,iA,S]
def iC : B := ⟨355000000000,355000000000⟩
theorem cC : iC.holds (0.355) := by norm_num [B.holds,iC,S]
def iZ : B := ⟨1400000000000,1400000000000⟩
theorem cZ : iZ.holds (1.4) := by norm_num [B.holds,iZ,S]
end AGlob.Entry
