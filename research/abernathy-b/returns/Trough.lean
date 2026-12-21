import Rising
namespace AGlob.Entry
open Set
set_option autoImplicit false
set_option maxHeartbeats 2600000

def Trough (b : ℝ) (x : Pt) (r s t : ℝ) : Prop :=
  0.09 < qw b*x 1 ∧ x 1 < 1 ∧ qw b*x 2 < 1.4 ∧ fy b x = 0 ∧ 0 ≤ accel b x ∧
  r ∈ Ioo (0:ℝ) 1 ∧ s ∈ Ico (0:ℝ) 2.4 ∧ t ∈ Ico (0:ℝ) 0.3 ∧
  let A := (qw b-0.09)*r
  let L := qw b*x 1+shiftQ b
  qw b*x 1 = qw b-A ∧ qw b*x 2 = qw b+A*(s-1) ∧
  physW b x = L*(1+A*t) ∧ gg*Uc b x*physW b x = (dd+qw b*x 2)*(qw b*x 1) ∧
  testMin (qw b*x 1) (qw b*x 2) (shiftQ b) A s t ≤ 0

theorem trough_of_point {b : ℝ} {x : Pt} (h : TroughPoint b x) :
    ∃ r s t, Trough b x r s t := by
  obtain ⟨l,u,z,f,d,r,hr,s,hs,t,ht,q⟩ := h
  exact ⟨r,s,t,l,u,z,f,d,hr,hs,ht,q⟩

/-- Use the equivalent form Z = Y + A*s. The fractional test compares two
    nonnegative expressions after division by the positive 1 + A*t. -/
def excludeLow (a : Tile) : Bool :=
  let v := vB a.beta
  let h := hB a.beta
  let q := qB a.beta
  let delta := q.sub iN
  let A := delta.mul a.r
  let Y := iN.add (delta.mul (iO.sub a.r))
  let Z := Y.add (A.mul a.s)
  let L := Y.add h
  let dz := iD.add Z
  let gl := iG.mul L
  let lv := L.mul v
  let P := ((iO.add iK).add iM).add ((iO.add (((iD.sub h).mul h).div lv)).div iG)
  let F := (dz.mul Y).div gl
  let V := (a.s.mul ((iO.sub (iE.div dz)).add (Y.div gl))).add ((a.t.mul iM).mul L)
  let W := iO.add (A.mul a.t)
  gl.pos && lv.pos && P.lt (V.add ((a.t.mul (iF.sub F)).div W))

theorem test_fraction {Y Z h A s t : ℝ} (ap : 0 ≤ A) (tp : 0 ≤ t)
    (test : testMin Y Z h A s t ≤ 0) :
    let L := Y+h
    let P := 1+kk+mm+(1+(dd-h)*h/(L*(L+A)))/gg
    let F := (dd+Z)*Y/(gg*L)
    let V := s*(1-ee/(dd+Z)+Y/(gg*L))+t*mm*L
    V + t*(ff-F)/(1+A*t) ≤ P := by
  dsimp only
  rw [← le_sub_iff_add_le',div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ap tp))]
  unfold testMin at test
  dsimp only at test
  linarith only [test]

theorem excludeLow_sound {b r s t : ℝ} {a : Tile} {x : Pt}
    (hb : 0.87899 ≤ b) (bu : b < 1) (mem : a.contains b r s t)
    (ok : Trough b x r s t) (cut : excludeLow a = true) : False := by
  obtain ⟨ib,ir,is',it⟩ := mem
  obtain ⟨yp,xl,zb,_,_,rr,ss,tt,ey,ez,_,_,test⟩ := ok
  have bp : 0 < b := by linarith only [hb]
  obtain ⟨iv,iq,ih,ev⟩ := param bp bu ib
  have qpos := qw_pos bp bu.le
  have qn := mul_lt_of_lt_one_right qpos xl
  have dh : shiftQ b ≤ dd := by
    unfold shiftQ
    rw [← mul_div_assoc]
    apply (div_le_iff₀ bp).mpr
    have le := mul_le_of_le_one_left qpos.le (show 1-b ≤ 1 by linarith)
    unfold dd
    linarith only [hb,le,qw_lt_one bp bu.le]
  have idel := iq.sub cN (yp.trans qn).le
  have ia := idel.mul ir
  have iy := cN.add (idel.mul (cO.sub ir rr.2.le))
  have eqy : 0.09+(qw b-0.09)*(1-r) = qw b*x 1 := by linarith only [ey]
  rw [eqy] at iy
  have iz := iy.add (ia.mul is')
  have eqz : qw b*x 1+(qw b-0.09)*r*s = qw b*x 2 := by linarith only [ey,ez]
  rw [eqz] at iz
  have il := iy.add ih
  have dz := cD.add iz
  have gl := cG.mul il
  have lv := il.mul iv
  have vId : vR b = qw b*x 1 + shiftQ b + (qw b-0.09)*r := by linarith only [ey,ev]
  rw [vId] at lv
  simp only [excludeLow,Bool.and_eq_true] at cut
  obtain ⟨⟨gpos,lpos⟩,bad⟩ := cut
  have pp := ((cO.add cK).add cM).add
    ((cO.add (((cD.sub ih dh).mul ih).div lv lpos)).div cG (by decide))
  have f := (dz.mul iy).div gl gpos
  have dsmall : ee/(dd+qw b*x 2) ≤ 1 := by
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg dd_pos iz.nn)).mpr
    unfold ee dd
    linarith only [iz.nn]
  have v := (is'.mul ((cO.sub (cE.div dz (pos_add (x:=iD) (by decide) _)) dsmall).add
    (iy.div gl gpos))).add ((it.mul cM).mul il)
  have fsmall : (dd+qw b*x 2)*(qw b*x 1)/(gg*(qw b*x 1+shiftQ b)) ≤ ff := by
    apply (div_le_iff₀ (gl.pos gpos)).mpr
    have e : dd+qw b*x 2 ≤ ff*gg := by unfold gg ff dd; linarith only [zb]
    linarith only [mul_le_mul_of_nonneg_right e iy.nn,
      mul_nonneg (mul_pos ff_pos gg_pos).le ih.nn]
  have w := cO.add (ia.mul it)
  have tot := v.add ((it.mul (cF.sub f fsmall)).div w (pos_add (x:=iO) (by decide) _))
  exact (test_fraction ia.nn tt.1 test).not_gt (pp.lt tot bad)
end AGlob.Entry
#print axioms AGlob.Entry.excludeLow_sound
