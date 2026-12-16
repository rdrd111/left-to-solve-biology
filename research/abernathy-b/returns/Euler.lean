import Region
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Euler

def path (F : Pt → Pt) (x : Pt) (h : ℝ) : ℕ → Pt
  | 0 => x
  | k+1 => path F x h k + h • F (path F x h k)

variable {F : Pt → Pt} {x w : Pt} {h C : ℝ} {i j : ℕ}

theorem forward (hp : 0 ≤ h) (ij : i ≤ j)
    (bound : ∀ k ∈ Icc i j, ‖F (path F x h k) - w‖ ≤ C) :
    ‖path F x h j - path F x h i - ((j:ℝ)*h-i*h) • w‖ ≤ C * ((j:ℝ)*h-i*h) := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    have prev := ih (fun k m => bound k ⟨m.1,m.2.trans (Nat.le_succ j)⟩)
    have extra : ‖h • (F (path F x h j)-w)‖ ≤ h*C := by
      rw [norm_smul,Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (bound j ⟨ij,Nat.le_succ j⟩) hp
    have e : path F x h (j+1) - path F x h i - (((j+1:ℕ):ℝ)*h-i*h) • w =
        (path F x h j - path F x h i - ((j:ℝ)*h-i*h) • w) + h • (F (path F x h j)-w) := by
      rw [path,Nat.cast_succ,add_mul,one_mul,add_sub_right_comm ((j:ℝ)*h),add_smul,smul_sub]
      abel
    rw [e,Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add prev extra).trans (by ring_nf; exact le_rfl))

theorem increment (hp : 0 ≤ h)
    (bound : ∀ k ∈ uIcc i j, ‖F (path F x h k) - w‖ ≤ C) :
    ‖path F x h j - path F x h i - ((j:ℝ)*h-i*h) • w‖ ≤ C * |(j:ℝ)*h-i*h| := by
  rcases le_total i j with ij|ji
  · rw [uIcc_of_le ij] at bound
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ij) hp))]
    exact forward hp ij bound
  rw [uIcc_of_ge ji] at bound
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ji) hp)),← norm_neg,
    neg_sub,← neg_sub ((i:ℝ)*h) ((j:ℝ)*h),neg_smul,sub_eq_neg_add]
  have swap : - (path F x h j - path F x h i) + - (((i:ℝ)*h - j*h) • w) =
      path F x h i - path F x h j - (((i:ℝ)*h - j*h) • w) := by abel
  rw [swap]
  exact forward hp ji bound

theorem speed (hp : 0 ≤ h) (bound : ∀ k, ‖F (path F x h k)‖ ≤ C) (i j : ℕ) :
    dist (path F x h j) (path F x h i) ≤ C * |(j:ℝ)*h-i*h| := by
  rw [dist_eq_norm]
  simpa only [smul_zero,sub_zero] using increment (x:=x) (F:=F) (w:=0) (i:=i) (j:=j) hp
    (C:=C) (fun k _ => by simpa using bound k)

def size (δ : ℝ) (n : ℕ) := δ / (n+1:ℝ)
def index (δ t : ℝ) (n : ℕ) := ⌊t / size δ n⌋₊
def atGrid (δ t : ℝ) (n : ℕ) := (index δ t n : ℝ) * size δ n
def sample (F : Pt → Pt) (x : Pt) (δ t : ℝ) (n : ℕ) :=
  path F x (size δ n) (index δ t n)

variable {δ t : ℝ}

theorem size_mem (d : 0 < δ) (n : ℕ) : size δ n ∈ Ioc (0:ℝ) δ := by
  unfold size
  exact ⟨by positivity,div_le_self d.le (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩

theorem time_close (d : 0 < δ) (ht : 0 ≤ t) : Tendsto (atGrid δ t) atTop (𝓝 t) := by
  have sm : Tendsto (size δ) atTop (𝓝 0) := by
    unfold size
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul δ
  have sl : Tendsto (fun n => t - size δ n) atTop (𝓝 t) := by
    simpa only [sub_zero] using sm.const_sub t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le sl tendsto_const_nhds
  · intro n
    have hp := (size_mem d n).1
    have h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (t/size δ n))
    unfold atGrid index
    linarith
  intro n
  have hp := (size_mem d n).1
  exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht hp.le))

end Euler
end
end AGlob.Entry
#print axioms AGlob.Entry.Euler.increment
#print axioms AGlob.Entry.Euler.time_close
