import Trace
import CarryChain

namespace AASDiag.Carry
open AGlob.Basin.Peak.Exclusion.FinalCheck.Checks

/-- Only the column arithmetic has been discharged on these data.
    The initial radii and local checks must still match actual panels. -/
theorem first_return_columns {s : System} {X Y : PMVec} {ps : List Panel}
    (init : vec start = radii X)
    (tests : Ready s Y (coefficients X) (vec (width (axes start))) traceRows ps) :
    complete s X Y ps.reverse = true := by
  apply complete_of_trace init passed _ tests
  intro h
  have n := size
  rw [h] at n
  contradiction

#print axioms first_return_columns
end AASDiag.Carry
