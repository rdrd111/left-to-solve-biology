import CarryLink

/-! Local panel constraints with no recursion through the error columns.
    These are the remaining premises after validating a trace independently. -/
namespace AASDiag.Carry
open AGlob.Basin.Peak
open AGlob.Basin.Peak.Exclusion.FinalCheck.Checks
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- All data for this test come from the panel, the corresponding row and
    its immediate predecessor. The analytic gate is still required. -/
structure Local (s : System) (x : TVec) (b : ZVec) (r : Row) (p : Panel) : Prop where
  matrix : mat r.matrix = p.endMatrix
  radius : vec r.radius = p.a.radius
  widthIn : b = vec r.input
  budget : ∀ i, vec r.input i ≤ p.a.input i
  center : x = p.X 0
  good : p.good s = true

def endpoint (p : Panel) : TVec := ∑ l ∈ Finset.range 16, p.X l

/-- Both lists here run forward in time, unlike the run in AASRun. -/
inductive Ready (s : System) (Y : PMVec) :
    TVec → ZVec → List Row → List Panel → Prop where
  | finish {x b} (bound : ∀ i, b i ≤ (Y i).r) (center : x = coefficients Y) :
      Ready s Y x b [] []
  | next {x b r p rs ps} (step : Local s x b r p)
      (tail : Ready s Y (endpoint p) (vec r.output) rs ps) :
      Ready s Y x b (r::rs) (p::ps)

theorem Ready.transport {s : System} {X Y : PMVec}
    {x : TVec} {b : ZVec} {rs : List Row} {ps : List Panel}
    (h : Ready s Y x b rs ps) {prior : List Panel} {vs : List V}
    (checked : check rs vs = true)
    (rep : reprs vs (run s X prior).1)
    (center : (run s X prior).1.x = x)
    (bound : (run s X prior).1.span = b)
    (valid : (run s X prior).2 = true) :
    (run s X (ps.reverse ++ prior)).2 = true ∧
      (run s X (ps.reverse ++ prior)).1.fits Y = true := by
  induction h generalizing prior vs with
  | finish hbound hx =>
    refine ⟨valid,decide_eq_true ?_⟩
    intro i
    change (run s X prior).1.span i ≤ (Y i).r ∧ ∀ k, (run s X prior).1.x i k = (Y i).a k
    rw [bound,center,hx]
    exact ⟨hbound i,fun k => rfl⟩
  | @next x b r p rs ps step tail ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [check,Bool.and_eq_true] at checked
    have test : (p.stepOK (run s X prior).1 s) = true := by
      rw [Panel.stepOK,Bool.and_eq_true]
      refine ⟨step.good,decide_eq_true ?_⟩
      intro i
      rw [bound,step.widthIn,center,step.center]
      exact ⟨step.budget i,fun k => rfl⟩
    have rep' := rep.advance_ok step.matrix step.radius
    apply ih (prior:=p::prior) checked.2 rep' rfl
    · have hrow := checked.1
      simp only [ok,decide_eq_true_eq] at hrow
      exact rep'.span.symm.trans (congrArg vec hrow.2.2)
    · rw [run]
      exact (Bool.and_eq_true _ _).mpr ⟨valid,test⟩

theorem complete_of_trace {s : System} {X Y : PMVec} {v : V}
    {rs : List Row} {ps : List Panel} (init : vec v = radii X)
    (checked : check rs (axes v) = true) (nonempty : rs ≠ [])
    (localTests : Ready s Y (coefficients X) (vec (width (axes v))) rs ps) :
    complete s X Y ps.reverse = true := by
  have rep := reprs.initial init
  have h := localTests.transport (X:=X) (prior:=[]) checked rep rfl rep.span.symm rfl
  rw [List.append_nil] at h
  have ne : ps ≠ [] := by
    intro e
    subst ps
    cases localTests
    exact nonempty rfl
  simp [complete,h.1,h.2,ne]

#print axioms Ready.transport
#print axioms complete_of_trace
end
end AASDiag.Carry
