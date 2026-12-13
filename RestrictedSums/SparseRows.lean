module

public import RestrictedSums.SparseDigits
public import RestrictedSums.BinaryRows

@[expose] public section

noncomputable section

namespace RestrictedSums.Chain.Sparse

open Polynomial

variable {core : Points} {order degree digit size count remaining support : ℕ} {loss : ℕ[X]}

theorem build {table : ℕ → List ℕ} {length : ℕ} (good : Twin.Group length table core)
    (ready : Ready core size count loss) (started : 0 < count) (large : 2 ≤ degree)
    (stage : count + support + 1 = 2 * degree) (room : length + count + remaining ≤ size)
    (fits : support ≤ length) (short : remaining ≤ support)
    (choice : digit ∈ values table support remaining) :
    Ready core size (count + remaining) (loss + term size degree digit) := by
  induction remaining generalizing count support digit loss with
  | zero =>
    simp only [values, List.mem_singleton] at choice
    simpa [choice, term] using ready
  | succ remaining ih =>
    rw [values, List.mem_eraseDups] at choice
    obtain ⟨left, member, right, rest, rfl⟩ := Twin.split choice
    have first := ready.step (by rw [good.1]; omega) started large stage (by rwa [good.1])
      (good.2.2 _ _ member)
    rw [term_add, ← add_assoc loss, show count + (remaining + 1) = count + 1 + remaining by omega]
    exact ih first (by omega) (by omega) (by omega) (by omega) (by omega) rest

def need (order : ℕ) := 2 * order + if order = 7 then 9 else 7

def Stage (core : Points) (order size degree : ℕ) (loss : ℕ[X]) :=
  ∃ count, Ready core size count loss ∧
    (degree ≤ order → 0 < count ∧ count + width order degree + 1 = 2 * degree)

theorem advance (good : Supply core) (large : 7 ≤ order) (small : order ≤ 16)
    (space : need order ≤ size) (start : 3 ≤ degree) (within : degree ≤ order)
    (prior : Stage core order size degree loss) (bound : digit ≤ digits order degree) :
    Stage core order size (degree + 1) (loss + term size degree digit) := by
  obtain ⟨count, ready, allowed⟩ := prior
  obtain ⟨positive, position⟩ := allowed within
  have choice := Twin.covered (data_at large small start within).1.1 bound
  have shape : 12 + count + steps order degree ≤ size ∧ width order degree ≤ 12 ∧
      steps order degree ≤ width order degree ∧
      (degree + 1 ≤ order → count + steps order degree + width order (degree + 1) + 1 =
        2 * (degree + 1)) := by
    unfold need at space
    unfold steps width peak at *
    split_ifs at * <;> omega
  have next := build good ready positive (by omega) position shape.1 shape.2.1 shape.2.2.1 choice
  exact ⟨_, next, fun le => ⟨by omega, shape.2.2.2 le⟩⟩

def model (good : Supply core) (large : 7 ≤ order) (small : order ≤ 16) :
    Binary.Template order (need order) (digits order) where
  state := Stage core order
  space := by unfold need; omega
  first := by rw [digits, ite_eq_left (by unfold peak; omega), ite_eq_left rfl]
  growth := fun degree started le => (data_at large small (by omega : 3 ≤ degree) le).1.2
  start := by
    intro size room
    have := good.1
    unfold need at room
    exact ⟨1, (Ready.seed good.2.1 (by omega)).free (by omega),
      fun _ => by unfold width peak; omega⟩
  next := fun _ _ space start le _ _ => advance good large small space start le
  finish := by
    rintro _ _ ⟨_, ⟨_, points, _, built⟩, _⟩
    exact ⟨points, built⟩

end RestrictedSums.Chain.Sparse
