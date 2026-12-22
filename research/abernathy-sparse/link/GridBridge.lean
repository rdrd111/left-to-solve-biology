import AASGrid
import Mathlib.Algebra.BigOperators.Fin
import Scale

/-!
Direct refinement of the 70-term polynomial certificate against the
unchanged AASGrid module in @0thomas, desk note 18088.
The PR 6 checker is imported unchanged. No enumeration of 4900 pairs.
-/

namespace AASDiag.Sparse.GridBridge
open AGlob.Basin.Peak
noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def exponent (i : Grid.Index) : Exp :=
  let v := Grid.E i
  ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩

theorem same_table : ∀ i : Fin 70, basis[i.val]? = some (exponent i) := by
  decide +kernel

theorem same_degree (i : Grid.Index) :
    (exponent i).deg = Grid.degree i := rfl

theorem same_join (i j : Grid.Index) :
    ((exponent i).add (exponent j)).rank % 70 = (Grid.join i j).val := rfl

def terms (v : List ℤ) : Grid.Terms := fun i => v[i.val]?.getD 0

theorem read_terms (p : Grid.Terms) : terms (List.ofFn p) = p := by
  funext i
  simp only [terms,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

theorem write_terms {v : List ℤ} (h : v.length = 70) :
    List.ofFn (terms v) = v := by
  apply List.ext_getElem (by rw [List.length_ofFn,h])
  intro i hi hv
  rw [List.getElem_ofFn]
  simp only [terms,List.getElem?_eq_getElem hv,Option.getD_some]

def atIndex (p : Grid.Terms) (i : Grid.Index) : Term := ⟨exponent i, p i⟩

theorem ofList_ofFn (p : Grid.Terms) :
    ofList (List.ofFn p) = List.ofFn (atIndex p) := by
  unfold ofList
  apply List.ext_getElem (by simp only [List.length_zipWith,basis_length,List.length_ofFn,min_self])
  intro i h₁ h₂
  have hi : i < 70 := by simpa only [List.length_ofFn] using h₂
  have hb : i < basis.length := by rw [basis_length]; exact hi
  have e := same_table ⟨i,hi⟩
  rw [List.getElem?_eq_getElem hb] at e
  rw [List.getElem_zipWith,List.getElem_ofFn,List.getElem_ofFn,Option.some.inj e]
  rfl

theorem same_pair (p q : Grid.Terms) (u i j : Grid.Index) :
    contribution u.val (atIndex p i) (atIndex q j) =
      if Grid.degree i + Grid.degree j ≤ 4 ∧ Grid.join i j = u then p i * q j else 0 := by
  unfold contribution
  apply if_congr _ rfl rfl
  exact and_congr Iff.rfl (@Fin.ext_iff 70 (Grid.join i j) u).symm

/-- Every pair in the list double sum contributes exactly the term in Grid.bin. -/
theorem bin_eq (p q : Grid.Terms) (u : Grid.Index) :
    bin u.val (ofList (List.ofFn p)) (ofList (List.ofFn q)) =
    Grid.bin Grid.degree Grid.join p q u := by
  rw [bin,ofList_ofFn,ofList_ofFn,List.map_ofFn,Fin.sum_ofFn,Grid.bin]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,List.map_ofFn,Fin.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  exact same_pair p q u i j

theorem same_slice (k : ℕ) (x : ℤ) : slice k x = Grid.slice k x := by
  simp only [slice,Grid.slice,Int.natCast_natAbs]

theorem same_packed (p : Grid.Terms) (k : ℕ) :
    (List.ofFn p).map (slice k) = List.ofFn (Grid.packed p k) := by
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => same_slice k (p i))

theorem reference_eq (p q : Grid.Terms) (k l : ℕ) (u : Grid.Index) :
    reference (List.ofFn p) (List.ofFn q) k l u.val =
    Grid.conv Grid.degree Grid.join p q k l u := by
  rw [reference,same_packed,same_packed,bin_eq]
  rfl

/-- A passing raw list witness yields the exact function on Fin 70. -/
theorem certified_conv {p q w : List ℤ} {k l : ℕ} (h : certify p q k l w = true) :
    terms (rescale (80-k-l) w) =
      Grid.conv Grid.degree Grid.join (terms p) (terms q) k l := by
  obtain ⟨_, hp, hq, _, hs⟩ := certify_sound p q k l w h
  funext i
  have r := reference_eq (terms p) (terms q) k l i
  rw [write_terms hp,write_terms hq] at r
  change (rescale (80-k-l) w)[i.val]?.getD 0 = _
  rw [hs i.val i.isLt,Option.getD_some,r]

/-- Lift an already checked vector equality, e.g. one of the PR 6 examples. -/
theorem of_reference {p q out : List ℤ} {k l : ℕ}
    (hp : p.length = 70) (hq : q.length = 70)
    (test : ∀ i : ℕ, i < 70 → out[i]? = some (reference p q k l i)) :
    terms out = Grid.conv Grid.degree Grid.join (terms p) (terms q) k l := by
  funext i
  have r := reference_eq (terms p) (terms q) k l i
  rw [write_terms hp,write_terms hq] at r
  change out[i.val]?.getD 0 = _
  rw [test i.val i.isLt,Option.getD_some,r]

/-- Checker on the actual function-valued coefficients of the upstream model. -/
def accepts (p q : Grid.Terms) (k l : ℕ) (w : List ℤ) : Bool :=
  certify (List.ofFn p) (List.ofFn q) k l w

theorem accepts_eq {p q : Grid.Terms} {k l : ℕ} {w : List ℤ}
    (ok : accepts p q k l w = true) :
    terms (rescale (80-k-l) w) = Grid.conv Grid.degree Grid.join p q k l := by
  have eq := certified_conv ok
  rw [read_terms,read_terms] at eq
  exact eq

/-- Replace only the dense coefficient calculation. The original Grid radius
    formula has no dependency on the result of the convolution. -/
def fromWitness (p q : Grid.Model) (k l : ℕ) (w : List ℤ) : Grid.Model :=
  ⟨terms (rescale (80-k-l) w), (Grid.mul p q k l).r⟩

theorem fromWitness_eq {p q : Grid.Model} {k l : ℕ} {w : List ℤ}
    (ok : accepts p.a q.a k l w = true) :
    fromWitness p q k l w = Grid.mul p q k l := by
  rw [fromWitness,accepts_eq ok]
  rfl

theorem checked_product {p q : Grid.Model} {k l : ℕ} {w : List ℤ}
    {z : Fin 4 → ℂ} {x y : ℂ}
    (ok : accepts p.a q.a k l w = true)
    (hz : ∀ j, ‖z j‖ ≤ 1) (hx : Grid.Encloses p z x) (hy : Grid.Encloses q z y)
    (hp : Grid.fits p.a k) (hq : Grid.fits q.a l) :
    Grid.Encloses (fromWitness p q k l w) z (x*y) := by
  rw [fromWitness_eq ok]
  exact Grid.checked_product hz hx hy hp hq

theorem checked_accumulation {p q s : Grid.Model} {k l : ℕ} {w : List ℤ}
    {z : Fin 4 → ℂ} {x y v : ℂ}
    (ok : accepts p.a q.a k l w = true) (hz : ∀ j, ‖z j‖ ≤ 1)
    (hs : Grid.Encloses s z v) (hx : Grid.Encloses p z x) (hy : Grid.Encloses q z y)
    (hp : Grid.fits p.a k) (hq : Grid.fits q.a l) :
    Grid.Encloses (s.add (fromWitness p q k l w)) z (v+x*y) := by
  rw [fromWitness_eq ok]
  exact Grid.checked_accumulation hz hs hx hy hp hq

#print axioms same_table
#print axioms bin_eq
#print axioms reference_eq
#print axioms certified_conv
#print axioms of_reference
#print axioms accepts_eq
#print axioms fromWitness_eq
#print axioms checked_product
#print axioms checked_accumulation
end
end AASDiag.Sparse.GridBridge
