import Basis

/- A double sum in the 70-term basis, using the rank and degree test
   of Grid.bin. This uses lists throughout and is independent of Mathlib. -/
namespace AASDiag.Sparse

theorem absent (e : Exp) (es : List Exp) (vs : List Int) (h : e ∉ es) :
    coeff e (es.zipWith Term.mk vs) = 0 := by
  induction es generalizing vs with
  | nil => rfl
  | cons a es ih =>
    cases vs with
    | nil => rfl
    | cons b vs =>
      simp only [List.mem_cons,not_or] at h
      rw [List.zipWith_cons_cons, coeff, ih vs h.2, if_neg (Ne.symm h.1), Int.zero_add]

theorem lookup (es : List Exp) (vs : List Int) (i : Nat) (e : Exp)
    (uniq : (es.map Exp.rank).Nodup) (atE : es[i]? = some e)
    (hv : i < vs.length) : coeff e (es.zipWith Term.mk vs) = vs[i] := by
  induction es generalizing vs i with
  | nil => simp at atE
  | cons a es ih =>
    rw [List.map_cons,List.nodup_cons] at uniq
    cases vs with
    | nil => simp at hv
    | cons b vs =>
      rw [List.zipWith_cons_cons,coeff]
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero] at atE
        have eq := Option.some.inj atE
        subst a
        have miss : e ∉ es := fun he => uniq.1 (List.mem_map_of_mem he)
        simp only [if_true, absent e es vs miss, Int.add_zero,List.getElem_cons_zero]
      | succ i =>
        rw [List.getElem?_cons_succ] at atE
        have ne : a ≠ e := by
          intro h
          subst a
          exact uniq.1 (List.mem_map_of_mem (List.mem_of_getElem? atE))
        rw [if_neg ne,Int.zero_add,List.getElem_cons_succ]
        exact ih vs i uniq.2 atE _

theorem rank_at {i : Nat} {u : Exp} (hi : i < 70) (hu : basis[i]? = some u) :
    u.rank = i := by
  have t := congrArg (fun es => es[i]?) ranks
  simp only [List.getElem?_map,hu,List.getElem?_range hi,Option.map_some,Option.some.injEq] at t
  exact t

theorem match_rank {i : Nat} {u : Exp} (hi : i < 70) (hu : basis[i]? = some u)
    (x y : Exp) :
    (x.deg+y.deg ≤ 4 ∧ (x.add y).rank % 70 = i) ↔ x.add y = u := by
  have deg : (x.add y).deg = x.deg + y.deg := by unfold Exp.add Exp.deg; dsimp; omega
  constructor
  · intro h
    have mem := basis_complete (x.add y) (by omega)
    have lt : (x.add y).rank < 70 := by
      obtain ⟨hl,_⟩ := List.getElem?_eq_some_iff.mp mem
      rwa [basis_length] at hl
    have eq := (Nat.mod_eq_of_lt lt).symm.trans h.2
    rw [eq,hu] at mem
    exact (Option.some.inj mem).symm
  · intro h
    rw [←deg,h,rank_at hi hu,Nat.mod_eq_of_lt hi]
    exact ⟨of_decide_eq_true (List.all_eq_true.mp degrees u (List.mem_of_getElem? hu)),rfl⟩

def contribution (i : Nat) (x y : Term) : Int :=
  if x.e.deg + y.e.deg ≤ 4 ∧ (x.e.add y.e).rank % 70 = i then x.v * y.v else 0

def bin (i : Nat) (p q : Poly) : Int :=
  (p.map (fun x => (q.map (contribution i x)).sum)).sum

theorem coeff_append (u : Exp) (p q : Poly) :
    coeff u (p ++ q) = coeff u p + coeff u q := by
  induction p with
  | nil => simp [coeff]
  | cons x xs ih => rw [List.cons_append,coeff,coeff,ih,Int.add_assoc]

theorem coeff_row {i : Nat} {u : Exp} (hi : i < 70) (hu : basis[i]? = some u)
    (x : Term) (q : Poly) :
    coeff u (q.map (timesTerm x)) = (q.map (contribution i x)).sum := by
  induction q with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,coeff,ih]
    unfold contribution timesTerm
    by_cases h : x.e.add y.e = u
    · rw [if_pos ((match_rank hi hu x.e y.e).mpr h), if_pos h]
    · rw [if_neg (mt (match_rank hi hu x.e y.e).mp h), if_neg h]

theorem coeff_times {i : Nat} {u : Exp} (hi : i < 70) (hu : basis[i]? = some u)
    (p q : Poly) : coeff u (times p q) = bin i p q := by
  unfold bin
  induction p with
  | nil => rfl
  | cons x xs ih => rw [times,coeff_append,coeff_row hi hu,ih,List.map_cons,List.sum_cons]

/-- Every successful certificate gives the exact 70 unscaled output sums. -/
theorem verify70_sound (p q w : List Int) (ok : verify70 p q w = true)
    (i : Nat) (hi : i < 70) :
    w[i]? = some (bin i (ofList p) (ofList q)) := by
  simp only [verify70,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hv : i < w.length := by rw [ok.1.2.2]; exact hi
  have hb : i < basis.length := by rw [basis_length]; exact hi
  have hu := List.getElem?_eq_getElem hb
  have hd : basis[i].deg ≤ 4 := of_decide_eq_true
    (List.all_eq_true.mp degrees _ (List.getElem_mem hb))
  have a := verify_sound _ _ _ ok.2 _ hd
  rw [coeff_times hi hu] at a
  have uniq : (basis.map Exp.rank).Nodup := by rw [ranks]; exact List.nodup_range
  rw [List.getElem?_eq_getElem hv,a]
  exact congrArg some (lookup basis w i _ uniq hu hv).symm

#print axioms basis_complete
#print axioms verify70_sound
end AASDiag.Sparse
