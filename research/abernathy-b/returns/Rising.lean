import Enclose
namespace AGlob.Entry
open Set
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Conditions of UpPoint with the three box coordinates exposed. -/
def Rising (b : ℝ) (x : Pt) (r s t : ℝ) : Prop :=
  r = Uc b x ∧ s = qw b*x 2 ∧ qw b*x 1 = 1/8 ∧
  r ∈ Icc (0.1:ℝ) 1 ∧ s ∈ Icc (0:ℝ) 1.4 ∧ t ∈ Icc (0.33:ℝ) 1 ∧
  physW b x = (1/8+shiftQ b)*t ∧ shiftQ b ≤ physW b x ∧
  1/8 ≤ 1.65*physW b x ∧ (dd+s)*(1/8) ≤ gg*r*physW b x ∧
  (ee/ff)*(physW b x-shiftQ b) ≤ s ∧
  0.31*(physW b x-shiftQ b)-1.75*shiftQ b ≤ s ∧ passes b x ∧
  shiftQ b*poly coeff r 13 ≤ 1/8 ∧ shiftQ b*(1+poly jc r 12) ≤ physW b x

theorem rising_of_up {b : ℝ} {x : Pt} (h : UpPoint b x) :
    ∃ r s t, Rising b x r s t := by
  obtain ⟨t,ht,e,p,q,k⟩ := h
  exact ⟨Uc b x,qw b*x 2,t,rfl,rfl,e,p,q,ht,k⟩

def excludeUp (a : Tile) : Bool :=
  let h := hB a.beta
  let w := (iY.add h).mul a.t
  let d := w.sub h
  let u := (iC.mul iN).div (iN.add h)
  let r := a.r
  let s := a.s
  w.lt h || (iT.mul w).lt iY || ((iG.mul r).mul w).lt ((iD.add s).mul iY) ||
  s.lt ((iE.div iF).mul d) || (s.add (iA.mul h)).lt (iR.mul d) ||
  (iY.lt s && ((((u.mul (iZ.sub iY)).mul (iO.sub r)).lt
      ((r.mul (s.sub iY)).mul (iO.sub u))) || (u.lt r && iO.lt (r.add s)))) ||
  iY.lt (h.mul (sumB cf r 13)) || w.lt (h.mul (iO.add (sumB jf r 12)))

theorem excludeUp_sound {b r s t : ℝ} {a : Tile} {x : Pt}
    (bp : 0 < b) (bu : b < 1) (mem : a.contains b r s t)
    (ok : Rising b x r s t) (cut : excludeUp a = true) : False := by
  obtain ⟨bb,br,bs,bt⟩ := mem
  obtain ⟨er,es,_,ur,_,_,ew,wh,wy,g,ef,rr,cond,h13,j12⟩ := ok
  have hh := (param bp bu bb).2.2.1
  have hw := (cY.add hh).mul bt
  rw [← ew] at hw
  have hd := hw.sub hh wh
  have hu : ((iC.mul iN).div (iN.add (hB a.beta))).holds (initialCap b) :=
    (cC.mul cN).div (cN.add hh) (pos_add (x:=iN) (by decide) _)
  have ul : initialCap b ≤ 1 := by
    unfold initialCap
    apply (div_le_iff₀ (by linarith only [hh.nn] : 0 < 0.09+shiftQ b)).mpr
    linarith only [hh.nn]
  simp only [excludeUp,Bool.or_eq_true,Bool.and_eq_true] at cut
  rcases cut with ((((((p|p)|p)|p)|p)|⟨ys,p⟩)|p)|p
  · exact wh.not_gt (hw.lt hh p)
  · exact wy.not_gt ((cT.mul hw).lt cY p)
  · exact g.not_gt (((cG.mul br).mul hw).lt ((cD.add bs).mul cY) p)
  · exact ef.not_gt (bs.lt ((cE.div cF (by decide)).mul hd) p)
  · exact (sub_le_iff_le_add.mp rr).not_gt ((bs.add (cA.mul hh)).lt (cR.mul hd) p)
  · unfold passes at cond
    unfold Uc at er
    rw [← es,← er] at cond
    have yl := cY.lt bs ys
    rcases cond.resolve_left yl.not_ge with ⟨e,alt⟩
    rcases p with p|⟨pr,ps⟩
    · exact e.not_gt (((hu.mul (cZ.sub cY (by norm_num))).mul (cO.sub br ur.2)).lt
        ((br.mul (bs.sub cY yl.le)).mul (cO.sub hu ul)) p)
    · exact (alt.resolve_left (hu.lt br pr).not_ge).not_gt (cO.lt (br.add bs) ps)
  · exact h13.not_gt (cY.lt (hh.mul (sum_ok cf_ok br 13)) p)
  · exact j12.not_gt (hw.lt (hh.mul (cO.add (sum_ok jf_ok br 12))) p)

end AGlob.Entry
#print axioms AGlob.Entry.excludeUp_sound
