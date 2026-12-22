import GridBridge
import Completeness

/-! No false negatives for products satisfying the original packing conditions.
    The verifier tests a single sum of norms, so separate bounds on individual
    output entries alone would not suffice here. -/
namespace AASDiag.Sparse.GridBridge
open AGlob.Basin.Peak
noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem norm_as_sum (p : Poly) :
    (Sparse.norm p : ℤ) = (p.map fun t => |t.v|).sum := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [Sparse.norm,Int.natCast_add,Int.natCast_natAbs,ih,List.map_cons,List.sum_cons]

theorem norm_mass (p : Grid.Terms) :
    (Sparse.norm (ofList (List.ofFn p)) : ℤ) = Grid.mass p := by
  rw [norm_as_sum,ofList_ofFn,List.map_ofFn,Fin.sum_ofFn]
  rfl

theorem mass_bin (p q : Grid.Terms) :
    Grid.mass (Grid.bin Grid.degree Grid.join p q) ≤ Grid.mass p * Grid.mass q := by
  let f (i j u : Grid.Index) := if Grid.degree i + Grid.degree j ≤ 4 ∧ Grid.join i j = u
    then p i * q j else 0
  have one (i j : Grid.Index) : (∑ u, |f i j u|) ≤ |p i| * |q j| := by
    by_cases h : Grid.degree i + Grid.degree j ≤ 4
    · simp [f,h,abs_mul,apply_ite abs]
    · simp [f,h]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc
    Grid.mass (Grid.bin Grid.degree Grid.join p q)
        ≤ ∑ u, ∑ i, ∑ j, |f i j u| := by
          apply Finset.sum_le_sum
          intro u _
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i, ∑ j, ∑ u, |f i j u| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ Grid.mass p * Grid.mass q := by
          rw [Grid.mass,Grid.mass,Finset.sum_mul]
          apply Finset.sum_le_sum
          intro i _
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => one i j

theorem size_check (p q : Grid.Terms)
    (hp : Grid.mass p < 2^62) (hq : Grid.mass q < 2^62) :
    Sparse.norm (ofList (List.ofFn p)) * Sparse.norm (ofList (List.ofFn q)) +
      Sparse.norm (ofList (List.ofFn (Grid.bin Grid.degree Grid.join p q))) < 2^125 := by
  have small : Grid.mass p * Grid.mass q < 2^124 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp.le (Grid.mass_pos _))
      (mul_lt_mul_of_pos_left hq (by decide : (0:ℤ) < 2^62))
  have b := mass_bin p q
  rw [← Int.ofNat_lt,Int.natCast_add,Int.natCast_mul,norm_mass,norm_mass,norm_mass]
  omega

theorem coeff_ofFn (p : Grid.Terms) (e : Exp)
    (i : Grid.Index) (hi : basis[i.val]? = some e) :
    coeff e (ofList (List.ofFn p)) = p i := by
  have uniq : (basis.map Exp.rank).Nodup := by rw [ranks]; exact List.nodup_range
  have hv : i.val < (List.ofFn p).length := by rw [List.length_ofFn]; exact i.isLt
  rw [ofList,lookup _ _ _ _ uniq hi hv,List.getElem_ofFn]

theorem complete70 (p q : Grid.Terms) (hp : Grid.mass p < 2^62) (hq : Grid.mass q < 2^62) :
    verify70 (List.ofFn p) (List.ofFn q)
      (List.ofFn (Grid.bin Grid.degree Grid.join p q)) = true := by
  unfold verify70
  rw [Bool.and_eq_true]
  refine ⟨by simp, (verify_iff _ _ _).mpr ⟨size_check p q hp hq,?_⟩⟩
  intro e h
  have hit := basis_complete e h
  have hi : e.rank < 70 := by
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    rwa [basis_length] at lt
  let i : Grid.Index := ⟨e.rank,hi⟩
  rw [coeff_times hi hit, coeff_ofFn _ e i hit]
  exact bin_eq p q i

/-- The witness is the complete vector of raw sums, before the final division. -/
def raw (p q : Grid.Terms) (k l : ℕ) :=
  List.ofFn (Grid.bin Grid.degree Grid.join (Grid.packed p k) (Grid.packed q l))

theorem exact_witness {p q : Grid.Terms} {k l : ℕ}
    (hp : Grid.fits p k) (hq : Grid.fits q l) (w : List ℤ) :
    accepts p q k l w = true ↔ w = raw p q k l := by
  have good := complete70 _ _ (Grid.packed_width hp) (Grid.packed_width hq)
  unfold accepts certify
  rw [same_packed,same_packed,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro test
    exact unique_output _ _ _ _ test.2 good
  · intro h
    subst w
    exact ⟨⟨hp.1,hq.1⟩,good⟩

#print axioms norm_mass
#print axioms mass_bin
#print axioms size_check
#print axioms complete70
#print axioms exact_witness
end
end AASDiag.Sparse.GridBridge
