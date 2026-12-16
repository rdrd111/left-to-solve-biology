import Certified
namespace AGlob.Entry
open Bio.oncolytic_virotherapy_abernathy_conjecture Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

def state (b : ℝ) (x : Pt) : Pt :=
  ![Uc b x, qw b*x 1, qw b*x 2, physW b x]

def center (b : ℝ) : Pt := ![pw b,qw b,qw b,vR b]
def amp (b r : ℝ) := (qw b-0.09)*r

/-- Input to transfer in the two charts of the return calculation. -/
def input (m : Mode) (b r s t : ℝ) : Pt :=
  match m with
  | .up => ![r,1/8,s,(1/8+shiftQ b)*t]
  | .low =>
    let a := amp b r
    let L := vR b-a
    let u := ((1-shiftQ b/L)*(s-1)-(1-b)*(dd+qw b)/L-gg*(pw b*t)) /
      (gg*(1+a*t))
    ![u,-1,s-1,t*L-1]

def decode (m : Mode) (b r : ℝ) (y : Pt) : Pt :=
  match m with
  | .up => y
  | .low => fun i => center b i + amp b r*y i

theorem initial_u {b a L z t u : ℝ} (bp : 0 < b) (lp : 0 < L)
    (at0 : 0 ≤ a*t) (hl : L = vR b-a)
    (e : gg*u*(L*(1+a*t)) = (dd+(qw b+a*z))*(L-shiftQ b)) :
    u = pw b + a*(((1-shiftQ b/L)*z-(1-b)*(dd+qw b)/L-gg*(pw b*t)) /
      (gg*(1+a*t))) := by
  have ht : 0 < 1+a*t := by linarith
  have hg := gg_pos
  have hv : qw b = b*vR b := by unfold qw vR; rw [mul_div_assoc]
  have hh : shiftQ b = (1-b)*vR b := by
    unfold shiftQ
    rw [hv,mul_div_cancel_left₀ _ bp.ne']
  have rel : (1-b)*L-shiftQ b = -(1-b)*a := by rw [hl,hh]; ring
  field_simp
  linear_combination e + (dd+qw b)*rel - L*(pq_rel bp.le)

theorem initial {m : Mode} {b r s t : ℝ} {x : Pt} (bp : 0 < b) (bu : b < 1)
    (ok : feasible m b x r s t) :
    state b x = decode m b r (input m b r s t) ∧ (m = .low → 0 < amp b r) := by
  cases m with
  | up =>
    obtain ⟨er,es,ey,_,_,_,ew,_⟩ := ok
    exact ⟨by simp [state,decode,input,er,es,ey,ew],by simp⟩
  | low =>
    obtain ⟨hy,hx,_,_,_,_,_,ht,ey,ez,ew,eg,_⟩ := ok
    have q := qw_pos bp bu.le
    have hv : vR b = qw b+shiftQ b := by
      unfold shiftQ
      have e : qw b/b = vR b := by unfold qw vR; field_simp
      rw [e]
      have he : qw b = b*vR b := by unfold qw vR; rw [mul_div_assoc]
      rw [he]; ring
    have ha : 0 < amp b r := by unfold amp; nlinarith
    have hl : qw b*x 1+shiftQ b = vR b-amp b r := by rw [hv,ey]; unfold amp; ring
    have hw : 0 < qw b*x 1+shiftQ b := by
      have := mul_pos (sub_pos.mpr bu) (div_pos q bp)
      unfold shiftQ
      linarith
    rw [ew,ez] at eg
    have eu := initial_u (z:=s-1) bp hw (mul_nonneg ha.le ht.1) hl
      (u:=Uc b x) (by rw [add_sub_cancel_right]; exact eg)
    rw [hl] at eu ew
    refine ⟨?_,fun _ => ha⟩
    funext i
    fin_cases i <;> simp [state,decode,center,input,eu,ey,ez,ew,amp] <;> ring

def rhs (b : ℝ) (x : Pt) : Pt :=
  ![x 0*(1-x 0-kon x),gg*x 3*x 0-(dd+x 2)*x 1,
    ee*(x 1-x 2),ff*(x 1-x 3+shiftQ b)]

def scaled (b a : ℝ) (x : Pt) : Pt :=
  ![-(pw b+a*x 0)*(x 0+kon x),
    gg*((vR b+a*x 3)*x 0+pw b*x 3)-(dd+(qw b+a*x 2))*x 1-qw b*x 2,
    ee*(x 1-x 2),ff*(x 1-x 3)]

theorem rhs_scaled {b : ℝ} (bp : 0 < b) (r : ℝ) (x : Pt) (i : Fin 4) :
    rhs b (decode .low b r x) i = amp b r * scaled b (amp b r) x i := by
  have hv : qw b/b = vR b := by unfold qw vR; field_simp
  have he := pqi_sum bp
  rw [hv] at he
  have hq : b*vR b = qw b := by unfold qw vR; rw [mul_div_assoc]
  have hg : gg*pw b*vR b = (dd+qw b)*qw b := by
    rw [pq_rel bp.le, mul_comm b, mul_assoc,hq]
  fin_cases i <;> simp [rhs,decode,center,scaled,kon,shiftQ,hv]
  · linear_combination -(pw b+amp b r*x 0)*he
  · linear_combination hg
  · ring
  · linear_combination -ff*hq

theorem rhs_state {b : ℝ} (bp : 0 < b) (x : Pt) (i : Fin 4) :
    rhs b (state b x) i = (if i = 0 then pw b else qw b)*flow b x i := by
  have hv : b*(qw b/b) = qw b := mul_div_cancel₀ _ bp.ne'
  have he := pqi_sum bp
  have hg := pq_rel bp.le
  fin_cases i <;> simp [rhs,state,Uc,physW,flow,gain,ell,kon,fy,shiftQ]
  · linear_combination -(pw b*x 0)*he + (pw b*x 0*mm)*hv
  · rw [show gg*((1-b)*(qw b/b)+qw b*x 3)*(pw b*x 0) =
        gg*pw b*x 0*((1-b)*(qw b/b)+qw b*x 3) by ring,hg]
    linear_combination (dd+qw b)*x 0*(1-b)*hv
  · ring
  · ring

theorem transfer_entry {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {x : ℝ → State} (hs : IsSolution (nw b) x) (h0 : 0 < U (x 0))
    (nt : ¬ Tendsto x atTop (𝓝 (eq4 b))) :
    let K := omega4 (fun v => normX b (x v))
    ∃ m a, Kept m a ∧ ∃ z ∈ K, ∃ r s t, a.contains b r s t ∧
      feasible m b z r s t ∧ state b z = decode m b r (input m b r s t) ∧
      (m = .low → 0 < amp b r ∧ ∀ w ∈ K, z 1 ≤ w 1) := by
  obtain ⟨m,a,k,z,hz,r,s,t,mem,ok,minimal⟩ := certified_entry hb hu hs h0 nt
  obtain ⟨e,p⟩ := initial (by linarith : 0 < b) hu ok
  exact ⟨m,a,k,z,hz,r,s,t,mem,ok,e,fun h => ⟨p h,minimal h⟩⟩
end
end AGlob.Entry
#print axioms AGlob.Entry.transfer_entry
#print axioms AGlob.Entry.rhs_scaled
#print axioms AGlob.Entry.rhs_state
