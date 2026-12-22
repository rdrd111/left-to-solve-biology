import Carry
import CarrySlice
import Mathlib.Tactic.FinCases

namespace AASDiag.Carry
open AGlob.Basin.Peak
open AGlob.Basin.Peak.Exclusion.FinalCheck.Checks
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def vec (v : V) : ZVec := ![v.a,v.b,v.c,v.d]
def mat (m : M) : ZMat := ![vec m.a,vec m.b,vec m.c,vec m.d]
def cols (vs : List V) : Multiset ZVec := (vs : Multiset V).map vec
def reprs (vs : List V) (d : Family) : Prop := cols vs = Finset.univ.val.map d.V

theorem dot_ok (m v : V) : dot m v = ∑ j, Grid.up (vec m j) (vec v j) := by
  rw [Fin.sum_univ_four]
  simp only [Grid.up_eq]
  rfl

theorem act_ok (m : M) (v : V) : vec (act m v) = action (mat m) (vec v) := by
  funext i
  fin_cases i
  · exact dot_ok m.a v
  · exact dot_ok m.b v
  · exact dot_ok m.c v
  · exact dot_ok m.d v

theorem width_ok (vs : List V) (i : Fin 4) :
    vec (width vs) i = ((cols vs).map fun v => |v i|).sum := by
  induction vs with
  | nil => simp [cols,width,vec]; fin_cases i <;> rfl
  | cons v t ih =>
    have e : cols (v::t) = vec v ::ₘ cols t := rfl
    rw [e,Multiset.map_cons,Multiset.sum_cons,← ih,width]
    fin_cases i <;> simp [vec]

theorem reprs.span {vs : List V} {d : Family} (h : reprs vs d) :
    vec (width vs) = d.span := by
  funext i
  rw [width_ok,show cols vs = _ from h,Multiset.map_map]
  rfl

theorem reprs.count {vs : List V} {d : Family} (h : reprs vs d) :
    vs.length = Fintype.card d.ι := by
  have t := congrArg Multiset.card h
  simp only [cols,Multiset.card_map] at t
  exact t

def axis (r : ZVec) (j : Fin 4) : ZVec := fun i => if i = j then r i else 0
theorem active (r : ZVec) :
    Finset.univ.val.map (activeBox r) =
    ∑ j : Fin 4, if r j = 0 then (0 : Multiset ZVec) else {axis r j} := by
  let f (j : Fin 4) : Multiset ZVec := {axis r j}
  have e : Finset.univ.val.map (activeBox r) = ∑ j : Active r, f j.val := by
    rw [← Multiset.sum_map_singleton (Finset.univ.val.map (activeBox r)),Multiset.map_map]
    rfl
  rw [e,← Finset.sum_subtype (Finset.univ.filter fun i => r i ≠ 0)
     (by intro i; simp) f, Finset.sum_filter]
  simp only [f,ne_eq,ite_not]

theorem axes_ok (r : V) : cols (axes r) = Finset.univ.val.map (activeBox (vec r)) := by
  have a : axis (vec r) 0 = vec ⟨r.a,0,0,0⟩ := by funext i; fin_cases i <;> rfl
  have b : axis (vec r) 1 = vec ⟨0,r.b,0,0⟩ := by funext i; fin_cases i <;> rfl
  have c : axis (vec r) 2 = vec ⟨0,0,r.c,0⟩ := by funext i; fin_cases i <;> rfl
  have d : axis (vec r) 3 = vec ⟨0,0,0,r.d⟩ := by funext i; fin_cases i <;> rfl
  rw [active,Fin.sum_univ_four,a,b,c,d]
  by_cases ha : r.a = 0 <;> by_cases hb : r.b = 0 <;>
    by_cases hc : r.c = 0 <;> by_cases hd : r.d = 0 <;>
    simp [cols,axes,vec,ha,hb,hc,hd] <;> rfl

theorem reprs.initial {v : V} {X : PMVec} (h : vec v = radii X) :
    reprs (axes v) (Family.initial X) := by
  rw [reprs,axes_ok,h]
  rfl

theorem reprs.advance_ok {vs : List V} {d : Family} (h : reprs vs d)
    {r : Row} {p : Panel} (hm : mat r.matrix = p.endMatrix)
    (hr : vec r.radius = p.a.radius) :
    reprs (advance r vs) (p.carry d) := by
  have hc : vec (charge r.radius vs.length) = p.out d := by
    funext i
    rw [Panel.out,← hr,← h.count]
    fin_cases i <;> rfl
  have m : cols (vs.map (act r.matrix)) =
      Finset.univ.val.map (p.image d) := by
    unfold cols
    rw [← Multiset.map_coe,Multiset.map_map]
    have f : vec ∘ act r.matrix = action p.endMatrix ∘ vec :=
      funext fun v => (act_ok _ v).trans (by rw [hm]; rfl)
    rw [f,← Multiset.map_map,show (vs : Multiset V).map vec = _ from h,
        Multiset.map_map]
    rfl
  have add (l t : List V) : cols (l ++ t) = cols l + cols t := by
    rw [cols,← Multiset.coe_add,Multiset.map_add]
    rfl
  rw [reprs,advance,add,axes_ok,hc,m,add_comm]
  exact (Fast.Bundle.sum_map (p.image d) (activeBox (p.out d))).symm

#print axioms reprs.initial
#print axioms reprs.advance_ok
#print axioms reprs.span
end
end AASDiag.Carry
