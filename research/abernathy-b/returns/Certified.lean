import MinTree
import UpTree
import Mathlib.Tactic.IntervalCases
/-!
The nineteen input boxes of the two entry families.
The trace is an untrusted choice of how to split. Each "drop" leaf must
pass a proved exclusion test. All "keep" leaves remain obligations for
a later return argument.
-/
namespace AGlob.Entry
open Bio.oncolytic_virotherapy_abernathy_conjecture Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def forest : Mode → ℕ → Plan
  | .low,0 => low0
  | .low,1 => low1
  | .low,2 => low2
  | .low,3 => low3
  | .low,4 => low4
  | .low,5 => low5
  | .low,6 => low6
  | .low,7 => low7
  | .low,8 => low8
  | .low,9 => low9
  | .up,1 => up1
  | .up,2 => up2
  | .up,3 => up3
  | .up,4 => up4
  | .up,5 => up5
  | .up,6 => up6
  | .up,7 => up7
  | .up,8 => up8
  | .up,9 => up9
  | _,_ => .keep

theorem forest_ok (m : Mode) (i : ℕ) (lo : first m ≤ i) (hi : i < 10) :
    Plan.check m (forest m i) (root m i) = true := by
  cases m with
  | low =>
    interval_cases i
    · exact low0_ok
    · exact low1_ok
    · exact low2_ok
    · exact low3_ok
    · exact low4_ok
    · exact low5_ok
    · exact low6_ok
    · exact low7_ok
    · exact low8_ok
    · exact low9_ok
  | up =>
    change 1 ≤ i at lo
    interval_cases i
    · exact up1_ok
    · exact up2_ok
    · exact up3_ok
    · exact up4_ok
    · exact up5_ok
    · exact up6_ok
    · exact up7_ok
    · exact up8_ok
    · exact up9_ok

def total (m : Mode) (f : Plan → ℕ) : ℕ :=
  ((List.range 10).drop (first m) |>.map (fun i => f (forest m i))).sum

theorem totals :
    total .low Plan.numDrop = 1073 ∧ total .up Plan.numDrop = 5879 ∧
    total .low Plan.numKeep = 4967 ∧ total .up Plan.numKeep = 11791 ∧
    total .low Plan.numDrop + total .up Plan.numDrop = 6952 ∧
    total .low Plan.numKeep + total .up Plan.numKeep = 16758 := by decide +kernel

theorem ten_cover {r : ℝ} (m : Mode) (l : (first m:ℝ) ≤ 10*r) (u : r ≤ 1) :
    ∃ i : ℕ, first m ≤ i ∧ i < 10 ∧ (tenth i).holds r := by
  rcases u.eq_or_lt with e|e
  · subst r
    refine ⟨9,?_,by decide,?_⟩
    · cases m <;> decide
    · norm_num [B.holds,tenth,S]
  have nn := (Nat.cast_nonneg (α:=ℝ) (first m)).trans l
  have p := Nat.floor_le nn
  have q := Nat.lt_floor_add_one (10*r)
  refine ⟨⌊10*r⌋₊,Nat.le_floor l,(Nat.floor_lt nn).mpr (by norm_num; linarith),?_⟩
  norm_num [B.holds,tenth,S]
  constructor <;> linarith only [p,q]

theorem root_cover {b r s t : ℝ} {x : Pt} {m : Mode}
    (hb : 0.87899 ≤ b) (hu : b < 1) (ok : feasible m b x r s t) :
    ∃ i : ℕ, first m ≤ i ∧ i < 10 ∧ (root m i).contains b r s t := by
  have ib : B.holds ⟨878990000000,S⟩ b := by
    norm_num [B.holds,S]; constructor <;> linarith only [hb,hu]
  cases m with
  | low =>
    obtain ⟨_,_,_,_,_,hr,hs,ht,_⟩ := ok
    obtain ⟨i,lo,hi,ir⟩ := ten_cover .low (by norm_num [first]; linarith only [hr.1]) hr.2.le
    refine ⟨i,lo,hi,ib,ir,?_,?_⟩
    · norm_num [root,B.holds,S]; constructor <;> linarith only [hs.1,hs.2]
    · norm_num [root,B.holds,S]; constructor <;> linarith only [ht.1,ht.2]
  | up =>
    obtain ⟨_,_,_,hr,hs,ht,_⟩ := ok
    obtain ⟨i,lo,hi,ir⟩ := ten_cover .up (by norm_num [first]; linarith only [hr.1]) hr.2
    refine ⟨i,lo,hi,ib,ir,?_,?_⟩
    · norm_num [root,B.holds,S]; constructor <;> linarith only [hs.1,hs.2]
    · norm_num [root,B.holds,S]; constructor <;> linarith only [ht.1,ht.2]

def Kept (m : Mode) (a : Tile) : Prop :=
  ∃ i, first m ≤ i ∧ i < 10 ∧ (forest m i).retained (root m i) a

theorem locate {b r s t : ℝ} {x : Pt} {m : Mode}
    (hb : 0.87899 ≤ b) (hu : b < 1) (ok : feasible m b x r s t) :
    ∃ a : Tile, Kept m a ∧ a.contains b r s t := by
  obtain ⟨i,l,u,k⟩ := root_cover hb hu ok
  obtain ⟨a,p,q⟩ := Plan.sound hb hu k ok (forest_ok m i l u)
  exact ⟨a,⟨i,l,u,p⟩,q⟩

/-- All excluded leaves are impossible for the corresponding eligible points.
    A nonconvergent forward solution gives a surviving leaf with an actual
    point of its normalized omega-limit set. -/
theorem certified_entry {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {x : ℝ → State} (hs : IsSolution (nw b) x) (h0 : 0 < U (x 0))
    (nt : ¬ Tendsto x atTop (𝓝 (eq4 b))) :
    let K := omega4 (fun v => normX b (x v))
    ∃ m a, Kept m a ∧ ∃ z ∈ K, ∃ r s t, a.contains b r s t ∧
      feasible m b z r s t ∧ (m = .low → ∀ w ∈ K, z 1 ≤ w 1) := by
  obtain ⟨_,cases'⟩ := entry_reduction hb hu hs h0 nt
  rcases cases' with ⟨z,hz,h⟩|⟨z,hz,h,k⟩
  · obtain ⟨r,s,t,e⟩ := rising_of_up h
    obtain ⟨a,ha,mem⟩ := locate (m:=.up) hb hu e
    exact ⟨.up,a,ha,z,hz,r,s,t,mem,e,by intro q; cases q⟩
  · obtain ⟨r,s,t,e⟩ := trough_of_point h
    obtain ⟨a,ha,mem⟩ := locate (m:=.low) hb hu e
    exact ⟨.low,a,ha,z,hz,r,s,t,mem,e,fun _ => k⟩
end AGlob.Entry
#print axioms AGlob.Entry.totals
#print axioms AGlob.Entry.forest_ok
#print axioms AGlob.Entry.certified_entry
