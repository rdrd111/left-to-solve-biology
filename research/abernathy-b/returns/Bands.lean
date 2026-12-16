import Concavity
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Integer units are 10⁻⁸ for b, 10⁻⁵ for amplitude, 10⁻⁶ for offsets. -/
structure Band where
  l : ℕ
  h : ℕ
  low : ℕ
  high : ℕ
  ds : ℕ
  dt : ℕ
deriving DecidableEq

def bands : List Band := [
  ⟨87899000, 87905000, 6047, 9544, 400, 200⟩,
  ⟨87905000, 87915000, 6566, 10693, 400, 200⟩,
  ⟨87915000, 87929000, 7356, 12137, 400, 200⟩,
  ⟨87929000, 87950000, 8350, 14058, 400, 200⟩,
  ⟨87950000, 87980000, 9671, 16464, 400, 200⟩,
  ⟨87980000, 88020000, 11327, 19276, 900, 400⟩,
  ⟨88020000, 88070000, 13262, 22379, 900, 400⟩,
  ⟨88070000, 88150000, 15397, 26742, 900, 400⟩,
  ⟨88150000, 88250000, 18398, 31538, 900, 400⟩,
  ⟨88250000, 88400000, 21698, 37891, 1500, 600⟩,
  ⟨88400000, 88600000, 26069, 45397, 1500, 600⟩,
  ⟨88600000, 88900000, 31234, 55427, 1500, 600⟩,
  ⟨88900000, 89300000, 38135, 67454, 1500, 600⟩,
  ⟨89300000, 89800000, 46410, 81246, 2200, 800⟩,
  ⟨89800000, 90400000, 55899, 96770, 2200, 800⟩,
  ⟨90400000, 91200000, 66580, 116599, 2200, 800⟩,
  ⟨91200000, 92200000, 80223, 140981, 2200, 800⟩,
  ⟨92200000, 93400000, 96999, 170880, 2200, 800⟩,
  ⟨93400000, 94600000, 118051, 201379, 2200, 800⟩,
  ⟨94600000, 95600000, 145378, 226616, 2200, 800⟩,
  ⟨95600000, 96600000, 170615, 255588, 2200, 800⟩,
  ⟨96600000, 97400000, 199587, 283167, 2200, 800⟩,
  ⟨97400000, 98000000, 227166, 308088, 2600, 900⟩,
  ⟨98000000, 98500000, 252087, 333443, 2600, 900⟩,
  ⟨98500000, 99000000, 277442, 366161, 2600, 900⟩,
  ⟨99000000, 99300000, 310160, 392381, 2600, 900⟩,
  ⟨99300000, 99500000, 336380, 415153, 2600, 900⟩,
  ⟨99500000, 99700000, 359152, 446452, 2600, 900⟩,
  ⟨99700000, 99800000, 390451, 468760, 2600, 900⟩,
  ⟨99800000, 99900000, 412759, 502301, 2600, 900⟩,
  ⟨99900000, 99950000, 446300, 530747, 2600, 900⟩,
  ⟨99950000, 99980000, 474746, 561653, 2600, 900⟩,
  ⟨99980000, 99990000, 505652, 580604, 2500, 800⟩,
  ⟨99990000, 99995000, 524603, 596127, 2500, 800⟩,
  ⟨99995000, 99998000, 540126, 611765, 2500, 800⟩,
  ⟨99998000, 99999000, 555764, 620152, 2500, 800⟩,
  ⟨99999000, 99999500, 564151, 625905, 2500, 800⟩,
  ⟨99999500, 99999800, 569904, 630339, 2500, 800⟩,
  ⟨99999800, 99999900, 574338, 632081, 2500, 800⟩,
  ⟨99999900, 99999950, 576080, 633019, 2500, 800⟩,
  ⟨99999950, 100000000, 577018, 634010, 2500, 800⟩]

def Band.window (a : Band) : Window :=
  ⟨a.low/100000, a.high/100000, a.ds/1000000, a.dt/1000000⟩

def Band.contains (a : Band) (b : ℝ) : Prop :=
  (a.l:ℝ) ≤ b*100000000 ∧ b*100000000 < (a.h:ℝ)

def Band.valid (a : Band) : Prop :=
  a.l < a.h ∧ 0 < a.low ∧ a.low < a.high ∧ a.high ≤ 725000 ∧
  0 < a.ds ∧ a.ds ≤ 3000 ∧ 0 < a.dt ∧ a.dt ≤ 1000

instance (a : Band) : Decidable a.valid := by unfold Band.valid; infer_instance

def covers : ℕ → List Band → Bool
  | n, [] => decide (n = 100000000)
  | n, a :: rest => (decide (n = a.l) && decide a.valid) && covers a.h rest

theorem grid : covers 87899000 bands = true ∧ bands.length = 41 := by decide +kernel

theorem covers_valid {L : List Band} {n : ℕ} (h : covers n L = true) :
    ∀ a ∈ L, a.valid := by
  induction L generalizing n with
  | nil => simp
  | cons c cs ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | m
    · exact h.1.2
    · exact ih h.2 a m

theorem covers_sound {L : List Band} {n : ℕ} (h : covers n L = true)
    {x : ℝ} (low : (n:ℝ) ≤ x) (hi : x < 100000000) :
    ∃ a ∈ L, (a.l:ℝ) ≤ x ∧ x < (a.h:ℝ) := by
  induction L generalizing n with
  | nil =>
    simp only [covers,decide_eq_true_eq] at h
    rw [h] at low
    norm_num at low
    exact (hi.not_ge low).elim
  | cons a rest ih =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases small : x < (a.h:ℝ)
    · rw [h.1.1] at low
      exact ⟨a,List.mem_cons_self,low,small⟩
    obtain ⟨c,m,p⟩ := ih h.2 (le_of_not_gt small)
    exact ⟨c,List.mem_cons_of_mem _ m,p⟩

theorem select_band {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1) :
    ∃ a ∈ bands, a.contains b :=
  covers_sound (x:=b*100000000) grid.1 (by norm_num; linarith) (by linarith)

theorem Band.bounds {a : Band} (h : a ∈ bands) :
    0 < a.window.lo ∧ a.window.lo < a.window.hi ∧ a.window.hi ≤ 7.25 ∧
    0 < a.window.ds ∧ a.window.ds ≤ 0.003 ∧
    0 < a.window.dt ∧ a.window.dt ≤ 0.001 := by
  obtain ⟨_,u,v,w,r,s,t,j⟩ := covers_valid grid.1 _ h
  have u' : 0 < (a.low:ℝ) := by exact_mod_cast u
  have v' : (a.low:ℝ) < a.high := by exact_mod_cast v
  have w' : (a.high:ℝ) ≤ 725000 := by exact_mod_cast w
  have r' : 0 < (a.ds:ℝ) := by exact_mod_cast r
  have s' : (a.ds:ℝ) ≤ 3000 := by exact_mod_cast s
  have t' : 0 < (a.dt:ℝ) := by exact_mod_cast t
  have j' : (a.dt:ℝ) ≤ 1000 := by exact_mod_cast j
  simp only [window]
  exact ⟨by linarith only [u'],by linarith only [v'],by linarith only [w'],
    by linarith only [r'],by linarith only [s'],by linarith only [t'],by linarith only [j']⟩

theorem Band.nonempty {a : Band} (h : a ∈ bands) : a.window.core.Nonempty := by
  obtain ⟨_,v,_,r,_,t,_⟩ := bounds h
  exact ⟨(a.window.lo,0,0),⟨le_rfl,v.le⟩,⟨neg_nonpos.mpr r.le,r.le⟩,
    ⟨neg_nonpos.mpr t.le,t.le⟩⟩

theorem Band.subset {a : Band} (h : a ∈ bands) : a.window.core ⊆ a.window.outer := by
  obtain ⟨u,_,w,_⟩ := bounds h
  exact fun _ hp => ⟨⟨u.trans_le hp.1.1,hp.1.2.trans w⟩,hp.2⟩

theorem Band.domain {a : Band} (h : a ∈ bands) {p : Section}
    (m : p ∈ a.window.outer) : peakDomain p := by
  obtain ⟨_,_,_,_,s,_,j⟩ := bounds h
  exact ⟨m.1,(abs_le.mpr m.2.1).trans s,(abs_le.mpr m.2.2).trans j⟩

theorem band_sign {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {a : Band} (h : a ∈ bands) {p : Section} (m : p ∈ a.window.outer) :
    (∀ i, 0 < embedPeak b p i) ∧ event b (embedPeak b p) = 0 ∧
      acceleration b (embedPeak b p) < 0 :=
  peak_domain_sign hb hu (Band.domain h m)
end
end AGlob.Entry
#print axioms AGlob.Entry.grid
#print axioms AGlob.Entry.select_band
#print axioms AGlob.Entry.band_sign
