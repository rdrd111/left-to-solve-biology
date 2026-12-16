import Fixed
namespace AGlob.Entry
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Tile where
  beta : B
  r : B
  s : B
  t : B
deriving Repr

def Tile.contains (x : Tile) (b r s t : ℝ) :=
  x.beta.holds b ∧ x.r.holds r ∧ x.s.holds s ∧ x.t.holds t

def den (b : B) := ((iG.mul iM).add ((iG.mul (iO.add iK)).mul b)).add (b.mul b)
def vB (b : B) := (iG.sub (iD.mul b)).div (den b)
def qB (b : B) := b.mul (vB b)
def hB (b : B) := (iO.sub b).mul (vB b)
noncomputable def vR (b : ℝ) := (gg-dd*b)/lw b

theorem pos_add {x : B} (p : x.pos = true) (y : B) : (x.add y).pos = true := by
  apply decide_eq_true
  exact Nat.lt_of_lt_of_le (of_decide_eq_true p) (Nat.le_add_right _ _)
theorem den_pos (x : B) : (den x).pos = true :=
  pos_add (pos_add (x:=iG.mul iM) (by decide) _) _

theorem param {b : ℝ} {a : B} (p : 0 < b) (u : b < 1) (k : a.holds b) :
    (vB a).holds (vR b) ∧ (qB a).holds (qw b) ∧ (hB a).holds (shiftQ b) ∧
    vR b = qw b+shiftQ b := by
  have hd : (den a).holds (lw b) :=
    ((cG.mul cM).add ((cG.mul (cO.add cK)).mul k)).add (k.mul k)
  have hv : (vB a).holds (vR b) :=
    (cG.sub (cD.mul k) (sub_nonneg.mp (gd_pos u.le).le)).div hd (den_pos a)
  have q : qw b = b*vR b := by unfold qw vR; rw [mul_div_assoc]
  have h : shiftQ b = (1-b)*vR b := by
    unfold shiftQ
    rw [q,mul_div_cancel_left₀ _ p.ne']
  rw [h,q]
  exact ⟨hv,k.mul hv,(cO.sub k u.le).mul hv,by ring⟩

/-- The coefficient and power bounds are finite and computed by integer recursion. -/
def succB (n : ℕ) := (B.nat n).add iO
def cf : ℕ → B
  | 0 => iG.div (iD.add iO)
  | n+1 =>
    let j := succB n
    ((cf n).mul (j.add ((iG.mul iF).div (iF.add j)))).div ((iD.add j).add iO)
def jf (n : ℕ) := ((cf n).mul iF).div (iF.add (succB n))

theorem cf_ok (n : ℕ) : (cf n).holds (coeff n) := by
  induction n with
  | zero => exact cG.div (cD.add cO) (by decide)
  | succ n ih =>
    have j := (B.holds.nat n).add cO
    exact (ih.mul (j.add ((cG.mul cF).div (cF.add j)
      (pos_add (x:=iF) (by decide) _)))).div ((cD.add j).add cO)
      (pos_add (pos_add (x:=iD) (by decide) _) _)

theorem jf_ok (n : ℕ) : (jf n).holds (jc n) :=
  ((cf_ok n).mul cF).div (cF.add ((B.holds.nat n).add cO))
    (pos_add (x:=iF) (by decide) _)

def power (u : B) : ℕ → B
  | 0 => iO
  | n+1 => (power u n).mul u
theorem power_ok {u : B} {r : ℝ} (p : u.holds r) (n : ℕ) :
    (power u n).holds (r^n) := by
  induction n with
  | zero => rw [pow_zero]; exact cO
  | succ n ih => rw [pow_succ]; exact ih.mul p

def sumB (c : ℕ → B) (u : B) : ℕ → B
  | 0 => B.pt 0
  | n+1 => (sumB c u n).add ((c n).mul (power u (n+1)))

theorem sum_ok {c : ℕ → B} {f : ℕ → ℝ} {u : B} {r : ℝ}
    (hc : ∀ i, (c i).holds (f i)) (p : u.holds r) (n : ℕ) :
    (sumB c u n).holds (poly f r n) := by
  induction n with
  | zero => simp [poly,sumB,B.pt,B.holds]
  | succ n ih => exact ih.add ((hc n).mul (power_ok p (n+1)))

end AGlob.Entry
