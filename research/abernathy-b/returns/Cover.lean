import Trough
namespace AGlob.Entry
open Set
set_option autoImplicit false
set_option maxHeartbeats 2400000

inductive Mode | low | up
inductive Axis | beta | r | s | t
def Tile.split (a : Tile) (j : Axis) : Tile × Tile :=
  match j with
  | .beta => ({a with beta := a.beta.left},{a with beta := a.beta.right})
  | .r => ({a with r := a.r.left},{a with r := a.r.right})
  | .s => ({a with s := a.s.left},{a with s := a.s.right})
  | .t => ({a with t := a.t.left},{a with t := a.t.right})

theorem Tile.cover {a : Tile} {b r s t : ℝ} (p : a.contains b r s t) (j : Axis) :
    (a.split j).1.contains b r s t ∨ (a.split j).2.contains b r s t := by
  obtain ⟨hb,hr,hs,ht⟩ := p
  cases j with
  | beta =>
    rcases hb.split with k|k
    · exact .inl ⟨k,hr,hs,ht⟩
    · exact .inr ⟨k,hr,hs,ht⟩
  | r =>
    rcases hr.split with k|k
    · exact .inl ⟨hb,k,hs,ht⟩
    · exact .inr ⟨hb,k,hs,ht⟩
  | s =>
    rcases hs.split with k|k
    · exact .inl ⟨hb,hr,k,ht⟩
    · exact .inr ⟨hb,hr,k,ht⟩
  | t =>
    rcases ht.split with k|k
    · exact .inl ⟨hb,hr,hs,k⟩
    · exact .inr ⟨hb,hr,hs,k⟩

def feasible (m : Mode) : ℝ → Pt → ℝ → ℝ → ℝ → Prop :=
  match m with
  | .low => Trough
  | .up => Rising

def exclude (m : Mode) : Tile → Bool :=
  match m with
  | .low => excludeLow
  | .up => excludeUp

theorem exclude_sound {b r s t : ℝ} {a : Tile} {x : Pt} {m : Mode}
    (hb : 0.87899 ≤ b) (bu : b < 1) (mem : a.contains b r s t)
    (ok : feasible m b x r s t) (cut : exclude m a = true) : False := by
  cases m with
  | low => exact excludeLow_sound hb bu mem ok cut
  | up => exact excludeUp_sound (by linarith only [hb]) bu mem ok cut

/-- Only the split axes and leaf classifications come from the trace.
    The kernel recomputes every midpoint from the integer root endpoints. -/
inductive Plan
| keep
| drop
| fork (j : Axis) (l r : Plan)

namespace Plan
def check (m : Mode) : Plan → Tile → Bool
  | keep,_ => true
  | drop,a => exclude m a
  | fork j p q,a =>
      check m p (a.split j).1 && check m q (a.split j).2

def retained : Plan → Tile → Tile → Prop
  | keep,a,z => z = a
  | drop,_,_ => False
  | fork j p q,a,z =>
      retained p (a.split j).1 z ∨ retained q (a.split j).2 z

def numDrop : Plan → ℕ
  | keep => 0
  | drop => 1
  | fork _ p q => numDrop p + numDrop q

def numKeep : Plan → ℕ
  | keep => 1
  | drop => 0
  | fork _ p q => numKeep p + numKeep q

theorem sound {b r s t : ℝ} {a : Tile} {x : Pt} {m : Mode} {p : Plan}
    (hb : 0.87899 ≤ b) (bu : b < 1) (mem : a.contains b r s t)
    (ok : feasible m b x r s t) (cert : check m p a = true) :
    ∃ z, p.retained a z ∧ z.contains b r s t := by
  induction p generalizing a with
  | keep => exact ⟨a,rfl,mem⟩
  | drop => exact (exclude_sound hb bu mem ok cert).elim
  | fork j p q ih ik =>
    rw [check,Bool.and_eq_true] at cert
    rcases Tile.cover mem j with e|e
    · obtain ⟨z,hz,h⟩ := ih e cert.1
      exact ⟨z,Or.inl hz,h⟩
    · obtain ⟨z,hz,h⟩ := ik e cert.2
      exact ⟨z,Or.inr hz,h⟩
end Plan

def first : Mode → ℕ
  | .low => 0
  | .up => 1
def tenth (i : ℕ) : B := ⟨i*100000000000,(i+1)*100000000000⟩
def root (m : Mode) (i : ℕ) : Tile :=
  let b : B := ⟨878990000000,S⟩
  match m with
  | .low => ⟨b,tenth i,⟨0,2400000000000⟩,⟨0,300000000000⟩⟩
  | .up => ⟨b,tenth i,⟨0,1400000000000⟩,⟨330000000000,S⟩⟩

end AGlob.Entry
#print axioms AGlob.Entry.Plan.sound
