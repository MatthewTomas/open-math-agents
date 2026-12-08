import OMAStatements.S_mo_425858

-- Problem: A K3 cover over a del Pezzo surface: classes of square 4
-- Upstream: formal-conjectures statements/mo-425858.lean:0 (declaration OMA.S_mo_425858.main)
-- Credit: @MatthewTomas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_425858.main := by
  constructor
  · let f : ℤ → ℤ × ℤ × ℤ := fun k => (2 * k + 1, 2 * k ^ 2 + 2 * k + 1, 2 * k ^ 2 + 2 * k + 2)
    have hsub : Set.range f ⊆ {v : ℤ × ℤ × ℤ | v.2.2 ^ 2 - v.1 ^ 2 - v.2.1 ^ 2 = 2} := by
      rintro _ ⟨k, rfl⟩
      dsimp [f]
      ring
    have hinj : Function.Injective f := by
      intro k₁ k₂ h
      have h1 : 2 * k₁ + 1 = 2 * k₂ + 1 := congrArg Prod.fst h
      omega
    exact (Set.infinite_range_of_injective hinj).mono hsub
  · rintro ⟨x, y, z, hx, hy, hxy, heq⟩
    nlinarith
