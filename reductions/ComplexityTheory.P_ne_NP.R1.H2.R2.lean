import OMAReductions.R_ComplexityTheory_P_ne_NP_R1

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2 of step ComplexityTheory.P_ne_NP.R1.H2
-- Credit: @MatthewTomas

/-!
# Cook-Reckhow Propositional Proof Complexity Reduction of `ComplexityTheory.P_ne_NP.R1.H2`

Reduces the fixed-length NP separation `R1.H2` (and hence `P ≠ NP`) to the Cook-Reckhow
propositional proof complexity program (Cook and Reckhow, Journal of Symbolic Logic 44, 1979):

A CNF formula is encoded as a stream of 2-bit tokens scanned sequentially against a witness
assignment `w`:
- `(true, true)` is a positive literal for the current variable index,
- `(true, false)` is a negative literal for the current variable index,
- `(false, false)` skips the current variable index,
- `(false, true)` closes the current clause and resets the variable index to 0.

The three hypotheses split the route into two provable foundations and the open frontier:
- `H1`: verifying this exact-length CNF-SAT relation is in `IsPolyTime`.
- `H2`: Cook-Reckhow bridge: if CNF-SAT is in `IsPolyTime`, then CNF-UNSAT admits a
  polynomially bounded propositional proof system (`IsPolyTime` surjection onto UNSAT).
- `H3`: Cook-Reckhow conjecture (open; equivalent to `NP ≠ coNP`): no polynomially bounded
  propositional proof system exists for CNF-UNSAT.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2

open ComplexityTheory

def H1 : Prop :=
  let evalCNF := fun (x w : List Bool) =>
    (x.foldl (fun (st : Bool × Bool × ℕ × Option Bool) (b : Bool) =>
      match st.2.2.2 with
      | none => (st.1, st.2.1, st.2.2.1, some b)
      | some false =>
        if b then (st.1 && st.2.1, false, 0, none)
        else (st.1, st.2.1, st.2.2.1 + 1, none)
      | some true =>
        (st.1, st.2.1 || (w[st.2.2.1]?.getD false == b), st.2.2.1 + 1, none))
      (true, false, 0, none)).1
  IsPolyTime (fun p : List Bool × List Bool =>
    decide (p.2.length = p.1.length + 1) && evalCNF p.1 p.2)

def H2 : Prop :=
  let evalCNF := fun (x w : List Bool) =>
    (x.foldl (fun (st : Bool × Bool × ℕ × Option Bool) (b : Bool) =>
      match st.2.2.2 with
      | none => (st.1, st.2.1, st.2.2.1, some b)
      | some false =>
        if b then (st.1 && st.2.1, false, 0, none)
        else (st.1, st.2.1, st.2.2.1 + 1, none)
      | some true =>
        (st.1, st.2.1 || (w[st.2.2.1]?.getD false == b), st.2.2.1 + 1, none))
      (true, false, 0, none)).1
  (∀ L : List Bool → Bool,
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length = x.length + 1 ∧ evalCNF x w = true) →
    IsPolyTime L) →
  ∃ (proofSys : List Bool → List Bool) (p : Polynomial ℕ),
    IsPolyTime proofSys ∧
    (∀ π : List Bool, ∀ w : List Bool, w.length = (proofSys π).length + 1 →
      evalCNF (proofSys π) w = false) ∧
    (∀ φ : List Bool,
      (∀ w : List Bool, w.length = φ.length + 1 → evalCNF φ w = false) →
      ∃ π : List Bool, π.length ≤ p.eval φ.length ∧ proofSys π = φ)

def H3 : Prop :=
  let evalCNF := fun (x w : List Bool) =>
    (x.foldl (fun (st : Bool × Bool × ℕ × Option Bool) (b : Bool) =>
      match st.2.2.2 with
      | none => (st.1, st.2.1, st.2.2.1, some b)
      | some false =>
        if b then (st.1 && st.2.1, false, 0, none)
        else (st.1, st.2.1, st.2.2.1 + 1, none)
      | some true =>
        (st.1, st.2.1 || (w[st.2.2.1]?.getD false == b), st.2.2.1 + 1, none))
      (true, false, 0, none)).1
  ¬ ∃ (proofSys : List Bool → List Bool) (p : Polynomial ℕ),
    IsPolyTime proofSys ∧
    (∀ π : List Bool, ∀ w : List Bool, w.length = (proofSys π).length + 1 →
      evalCNF (proofSys π) w = false) ∧
    (∀ φ : List Bool,
      (∀ w : List Bool, w.length = φ.length + 1 → evalCNF φ w = false) →
      ∃ π : List Bool, π.length ≤ p.eval φ.length ∧ proofSys π = φ)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1.H2 := by
  intro h1 h2 h3
  let evalCNF : List Bool → List Bool → Bool := fun x w =>
    (x.foldl (fun (st : Bool × Bool × ℕ × Option Bool) (b : Bool) =>
      match st.2.2.2 with
      | none => (st.1, st.2.1, st.2.2.1, some b)
      | some false =>
        if b then (st.1 && st.2.1, false, 0, none)
        else (st.1, st.2.1, st.2.2.1 + 1, none)
      | some true =>
        (st.1, st.2.1 || (w[st.2.2.1]?.getD false == b), st.2.2.1 + 1, none))
      (true, false, 0, none)).1
  let R : (List Bool × List Bool) → Bool := fun p =>
    decide (p.2.length = p.1.length + 1) && evalCNF p.1 p.2
  let L : List Bool → Bool := fun x =>
    @decide (∃ w : List Bool, w.length = x.length + 1 ∧ evalCNF x w = true)
      (Classical.propDecidable _)
  refine ⟨1, R, L, h1, ?_, ?_, ?_⟩
  · intro x w hRw
    have hlen : decide (w.length = x.length + 1) = true := (Bool.and_eq_true _ _ |>.mp hRw).1
    simpa [pow_one] using of_decide_eq_true hlen
  · intro x
    simp only [L, R, pow_one, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, heval⟩
      exact ⟨w, hw, by simp [hw, heval]⟩
    · rintro ⟨w, hw, hRw⟩
      exact ⟨w, hw, (Bool.and_eq_true _ _ |>.mp hRw).2⟩
  · intro hLP
    apply h3
    apply h2
    intro L' hL'
    have hEq : L' = L := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [hL' x]
      simp only [L, decide_eq_true_eq]
      exact Iff.rfl
    rwa [hEq]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2
