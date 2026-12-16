import WideResult
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/- Bernstein bounds over x in [-0.01,1] and y in [0,1.57].
    Both polynomial identities below are checked by ring normalization. -/
namespace Shape

def mix (u a b : ℝ) := (1-u)*a + u*b
def quad (u a b c : ℝ) := mix u (mix u a b) (mix u b c)
def cubic (v a b c d : ℝ) := mix v (quad v a b c) (quad v b c d)

theorem mix_in {l h u a b : ℝ} (t : u ∈ Icc (0:ℝ) 1) (p : a ∈ Icc l h)
    (q : b ∈ Icc l h) : mix u a b ∈ Icc l h := by
  unfold mix
  have r := sub_nonneg.mpr t.2
  constructor
  · linarith only [mul_le_mul_of_nonneg_left p.1 r,mul_le_mul_of_nonneg_left q.1 t.1]
  · linarith only [mul_le_mul_of_nonneg_left p.2 r,mul_le_mul_of_nonneg_left q.2 t.1]

theorem quad_in {l h u a b c : ℝ} (t : u ∈ Icc (0:ℝ) 1)
    (p : a ∈ Icc l h) (q : b ∈ Icc l h) (r : c ∈ Icc l h) :
    quad u a b c ∈ Icc l h := mix_in t (mix_in t p q) (mix_in t q r)

theorem cubic_in {l h v a b c d : ℝ} (t : v ∈ Icc (0:ℝ) 1)
    (p : a ∈ Icc l h) (q : b ∈ Icc l h) (r : c ∈ Icc l h) (s : d ∈ Icc l h) :
    cubic v a b c d ∈ Icc l h := mix_in t (quad_in t p q r) (quad_in t q r s)

def bezS (u v : ℝ) : ℝ := cubic v
  (quad u (525633015073/1000000000000) (1236155237/2500000000) (46462621/100000000))
  (quad u (43079151912197/75000000000000) (1114595383919/2000000000000) (16359527381/30000000000))
  (quad u (6280911324615311/10000000000000000) (24730368212543/40000000000000) (453442046237/750000000000))
  (quad u (92772255858131787/125000000000000000) (14344271244587297/20000000000000000) (359002593783/500000000000))

def bezJ (u v : ℝ) : ℝ := cubic v
  (quad u (14992578971/500000000000) (314681973/10000000000) (81229/2500000))
  (quad u (2117342106433/75000000000000) (34736062267/1200000000000) (876233483/30000000000))
  (quad u (381616461892867/15000000000000000) (15424341162043/600000000000000) (3325321117/125000000000))
  (quad u (9335667673319847/500000000000000000) (99796838807687/5000000000000000) (239963984929/12500000000000))

def uB (b : ℝ) := ((100*b-88)/12+0.01)/1.01
def vA (A : ℝ) := (2*A/(A+2))/1.57

theorem eqS (b A : ℝ) : profileS b A = bezS (uB b) (vA A) := by
  unfold profileS bezS uB vA
  dsimp only
  generalize (100*b-88)/12 = x
  generalize 2*A/(A+2) = y
  unfold cubic quad mix
  ring

theorem eqJ (b A : ℝ) : profileJ b A = bezJ (uB b) (vA A) := by
  unfold profileJ bezJ uB vA
  dsimp only
  generalize (100*b-88)/12 = x
  generalize 2*A/(A+2) = y
  unfold cubic quad mix
  ring

theorem profile_bounds {b A : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    (ha : A ∈ Ioc (0:ℝ) 7.25) :
    profileS b A ∈ Icc (0.46:ℝ) 0.745 ∧ profileJ b A ∈ Icc (0.018:ℝ) 0.0325 := by
  have x : uB b ∈ Icc (0:ℝ) 1 := by
    unfold uB
    constructor
    · exact div_nonneg (by linarith) (by norm_num)
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.01)]; linarith
  have ap := ha.1
  have y : vA A ∈ Icc (0:ℝ) 1 := by
    unfold vA
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.57),div_le_iff₀ (by positivity)]
    linarith only [ha.2]
  rw [eqS,eqJ]
  constructor
  · unfold bezS
    apply cubic_in y <;> apply quad_in x <;> norm_num
  · unfold bezJ
    apply cubic_in y <;> apply quad_in x <;> norm_num

end Shape
end
end AGlob.Entry
#print axioms AGlob.Entry.Shape.profile_bounds
