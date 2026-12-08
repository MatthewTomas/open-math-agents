import OMAStatements.S_mo_297150

-- Problem: Existence of isotopy preserving the action (MathOverflow 297150)
-- Credit: @MatthewTomas

noncomputable section

open Set MeasureTheory Real Filter
open scoped Topology

namespace OMA.Mo297150Proof

open OMA.S_mo_297150

abbrev V := Fin 4 → ℝ

/-! ### Section 1: Symplectic forms and smooth isotopy equivalence relation -/

/-- The 1-form pairing `ω(v, w) = v₀ w₂ + v₁ w₃`. -/
def ω (v w : V) : ℝ := v 0 * w 2 + v 1 * w 3

/-- The standard symplectic form `Ω(v, w) = ω(v, w) - ω(w, v)`. -/
def Ω (v w : V) : ℝ := ω v w - ω w v

/-- The standard complex structure `J v = (-v₂, -v₃, v₀, v₁)` satisfying `Ω v w = ∑ i, J v i * w i`. -/
def J (v : V) : V := ![-v 2, -v 3, v 0, v 1]

lemma Ω_self (v : V) : Ω v v = 0 := by simp [Ω]

lemma Ω_skew (v w : V) : Ω v w = -Ω w v := by unfold Ω; ring

lemma Ω_add_left (u v w : V) : Ω (u + v) w = Ω u w + Ω v w := by
  simp [Ω, ω]; ring

lemma Ω_add_right (u v w : V) : Ω u (v + w) = Ω u v + Ω u w := by
  simp [Ω, ω]; ring

lemma Ω_smul_left (c : ℝ) (v w : V) : Ω (c • v) w = c * Ω v w := by
  simp [Ω, ω]; ring

lemma Ω_smul_right (c : ℝ) (v w : V) : Ω v (c • w) = c * Ω v w := by
  simp [Ω, ω]; ring

lemma Ω_neg_left (v w : V) : Ω (-v) w = -Ω v w := by
  simp [Ω, ω]; ring

lemma Ω_neg_right (v w : V) : Ω v (-w) = -Ω v w := by
  simp [Ω, ω]; ring

lemma Ω_eq_dot_J (v w : V) : Ω v w = ∑ i : Fin 4, J v i * w i := by
  simp [Ω, ω, J, Fin.sum_univ_four]; ring

lemma J_J (v : V) : J (J v) = -v := by
  ext i; fin_cases i <;> simp [J]

lemma Ω_self_J (v : V) : Ω v (J v) = ∑ i : Fin 4, (v i) ^ 2 := by
  simp [Ω, ω, J, Fin.sum_univ_four]; ring

lemma Ω_eq_zero_iff (v : V) : (∀ w : V, Ω v w = 0) ↔ v = 0 := by
  constructor
  · intro h
    have h0 := h (J v)
    rw [Ω_self_J] at h0
    have hsq : ∀ i : Fin 4, (v i) ^ 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp h0 i (Finset.mem_univ i)
    ext i
    exact sq_eq_zero_iff.mp (hsq i)
  · rintro rfl w; simp [Ω, ω]

/-- Smooth transition function equal to `0` on `(-∞, 1/4]` and `1` on `[3/4, ∞)`. -/
def smoothStep (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

lemma smoothStep_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma smoothStep_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : smoothStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma smoothStep_one_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : smoothStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma smoothStep_mem_Icc (t : ℝ) : smoothStep t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Action-preserving smooth isotopy between two loops in `ℝ⁴`. -/
def Isotopic (γ₁ γ₂ : ℝ → V) : Prop :=
  ∃ Γ : ℝ → ℝ → V, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ p.1 p.2) ∧
    Γ 0 = γ₁ ∧ Γ 1 = γ₂ ∧ ∀ t ∈ Icc (0 : ℝ) 1, IsLoop (Γ t) ∧ action (Γ t) = action γ₁

lemma Isotopic.refl {γ : ℝ → V} (hγ : IsLoop γ) : Isotopic γ γ :=
  ⟨fun _ s => γ s, hγ.1.comp contDiff_snd, rfl, rfl, fun _ _ => ⟨hγ, rfl⟩⟩

lemma Isotopic.action_eq {γ₁ γ₂ : ℝ → V} (h : Isotopic γ₁ γ₂) : action γ₁ = action γ₂ := by
  rcases h with ⟨Γ, _, _, h1, hprop⟩
  have := (hprop 1 ⟨zero_le_one, le_rfl⟩).2
  rw [h1] at this
  exact this.symm

lemma Isotopic.symm {γ₁ γ₂ : ℝ → V} (h : Isotopic γ₁ γ₂) : Isotopic γ₂ γ₁ := by
  rcases h with ⟨Γ, hΓ, h0, h1, hprop⟩
  have hact : action γ₂ = action γ₁ := h1 ▸ (hprop 1 ⟨zero_le_one, le_rfl⟩).2
  refine ⟨fun t s => Γ (1 - t) s, ?_, ?_, ?_, ?_⟩
  · exact hΓ.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  · simp [h1]
  · simp [h0]
  · intro t ht
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨(hprop (1 - t) ht').1, (hprop (1 - t) ht').2.trans hact.symm⟩

lemma Isotopic.trans {γ₁ γ₂ γ₃ : ℝ → V} (h₁₂ : Isotopic γ₁ γ₂) (h₂₃ : Isotopic γ₂ γ₃) :
    Isotopic γ₁ γ₃ := by
  rcases h₁₂ with ⟨Γ₁, hΓ₁, h10, h11, hp1⟩
  rcases h₂₃ with ⟨Γ₂, hΓ₂, h20, h21, hp2⟩
  have hact12 : action γ₂ = action γ₁ := h11 ▸ (hp1 1 ⟨zero_le_one, le_rfl⟩).2
  let Γ : ℝ → ℝ → V := fun t s =>
    if t ≤ 1 / 2 then Γ₁ (smoothStep (2 * t)) s else Γ₂ (smoothStep (2 * t - 1)) s
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ⟨t, s⟩
    by_cases ht : t < 1 / 2
    · have hU : IsOpen {p : ℝ × ℝ | p.1 < 1 / 2} := isOpen_lt continuous_fst continuous_const
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ₁ (smoothStep (2 * p.1)) p.2) (t, s) :=
        (hΓ₁.comp ((smoothStep_contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).contDiffAt
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds ht] with p hp
      simp only [Γ, if_pos hp.le]
    · by_cases ht2 : 1 / 2 < t
      · have hU : IsOpen {p : ℝ × ℝ | 1 / 2 < p.1} := isOpen_lt continuous_const continuous_fst
        have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ₂ (smoothStep (2 * p.1 - 1)) p.2) (t, s) :=
          (hΓ₂.comp ((smoothStep_contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd)).contDiffAt
        refine hcd.congr_of_eventuallyEq ?_
        filter_upwards [hU.mem_nhds ht2] with p hp
        simp only [Γ, if_neg (not_le.mpr hp)]
      · have ht_eq : t = 1 / 2 := le_antisymm (not_lt.mp ht2) (not_lt.mp ht)
        have hU : IsOpen {p : ℝ × ℝ | 3 / 8 < p.1 ∧ p.1 < 5 / 8} :=
          (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
        have hmem : (t, s) ∈ {p : ℝ × ℝ | 3 / 8 < p.1 ∧ p.1 < 5 / 8} := by
          simp [ht_eq]; norm_num
        have hγ2_cd : ContDiff ℝ (⊤ : ℕ∞) γ₂ := (hp2 0 ⟨le_rfl, zero_le_one⟩).1.1 |> fun h => h20 ▸ h
        refine (hγ2_cd.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [hU.mem_nhds hmem] with p hp
        change Γ p.1 p.2 = γ₂ p.2
        simp only [Γ]
        split_ifs with hle
        · rw [smoothStep_one_of_ge (by linarith [hp.1]), h11]
        · rw [smoothStep_zero_of_le (by linarith [hp.2]), h20]
  · ext s i
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hs0 : smoothStep (2 * (0 : ℝ)) = 0 := smoothStep_zero_of_le (by norm_num)
    simp only [Γ, if_pos h0, hs0, h10]
  · ext s i
    have hnot : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    have hs1 : smoothStep (2 * (1 : ℝ) - 1) = 1 := smoothStep_one_of_ge (by norm_num)
    simp only [Γ, if_neg hnot, hs1, h21]
  · intro t ht
    simp only [Γ]
    split_ifs with hle
    · exact hp1 _ (smoothStep_mem_Icc _)
    · have h := hp2 (smoothStep (2 * t - 1)) (smoothStep_mem_Icc _)
      exact ⟨h.1, h.2.trans hact12⟩

/-! ### Section 2: Action formulas and basic isotopy moves -/

/-- Helper: derivative of a coordinate of a smooth curve `γ : ℝ → V`. -/
lemma deriv_coord {γ : ℝ → V} (hγ : Differentiable ℝ γ) (i : Fin 4) (s : ℝ) :
    deriv (fun u => γ u i) s = deriv γ s i := by
  have hd := (hγ s).hasDerivAt
  exact (hasDerivAt_pi.mp hd i).deriv

lemma action_eq_integral_ω {γ : ℝ → V} (hγ : Differentiable ℝ γ) :
    action γ = ∫ s in (0 : ℝ)..1, ω (γ s) (deriv γ s) := by
  unfold action ω
  congr 1; ext s
  rw [deriv_coord hγ 2 s, deriv_coord hγ 3 s]

lemma integral_deriv_periodic {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hper : ∀ s, F (s + 1) = F s) :
    ∫ s in (0 : ℝ)..1, deriv F s = 0 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (deriv F x) x :=
    fun x _ => (hF.differentiable (by simp) x).hasDerivAt
  have hint : IntervalIntegrable (deriv F) volume 0 1 :=
    (hF.continuous_deriv (by simp)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h1 := hper 0
  simp only [zero_add] at h1
  linarith

/-- Adding `f(s) • u` changes `action` linearly by `∫₀¹ f(s) Ω(u, γ'(s)) ds`. -/
lemma action_add_smul {γ : ℝ → V} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγp : ∀ s, γ (s + 1) = γ s)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfp : ∀ s, f (s + 1) = f s) (u : V) :
    action (fun s => γ s + f s • u) = action γ + ∫ s in (0 : ℝ)..1, f s * Ω u (deriv γ s) := by
  have hγd : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s => γ s + f s • u) :=
    hγ.add (hf.smul contDiff_const)
  have hsum_d : Differentiable ℝ (fun s => γ s + f s • u) := hsum_cd.differentiable (by simp)
  have hderiv_sum : ∀ s, deriv (fun s => γ s + f s • u) s = deriv γ s + deriv f s • u := by
    intro s
    have h1 := (hγd s).hasDerivAt
    have h2 := ((hfd s).hasDerivAt.smul_const u)
    exact (h1.add h2).deriv
  rw [action_eq_integral_ω hsum_d, action_eq_integral_ω hγd]
  have h_expand : ∀ s, ω (γ s + f s • u) (deriv (fun s => γ s + f s • u) s) =
      ω (γ s) (deriv γ s) + f s * Ω u (deriv γ s) +
        deriv (fun x => f x * ω (γ x) u) s +
        deriv (fun x => (1 / 2 : ℝ) * (f x) ^ 2 * ω u u) s := by
    intro s
    rw [hderiv_sum s]
    have hd1 : HasDerivAt (fun x => f x * ω (γ x) u)
        (deriv f s * ω (γ s) u + f s * ω (deriv γ s) u) s := by
      have hω : HasDerivAt (fun x => ω (γ x) u) (ω (deriv γ s) u) s := by
        unfold ω
        have h0 := (hasDerivAt_pi.mp (hγd s).hasDerivAt 0).mul_const (u 2)
        have h1 := (hasDerivAt_pi.mp (hγd s).hasDerivAt 1).mul_const (u 3)
        exact h0.add h1
      exact (hfd s).hasDerivAt.mul hω
    have hd2 : HasDerivAt (fun x => (1 / 2 : ℝ) * (f x) ^ 2 * ω u u)
        (f s * deriv f s * ω u u) s := by
      have hmul := (hfd s).hasDerivAt.fun_mul (hfd s).hasDerivAt
      have hsq : HasDerivAt (fun x => (f x) ^ 2) (deriv f s * f s + f s * deriv f s) s := by
        simpa only [sq] using hmul
      have hsc := (hsq.const_mul (1 / 2 : ℝ)).mul_const (ω u u)
      have hval : (1 / 2 : ℝ) * (deriv f s * f s + f s * deriv f s) * ω u u = f s * deriv f s * ω u u := by ring
      rwa [hval] at hsc
    rw [hd1.deriv, hd2.deriv]
    simp only [ω, Ω, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcont1 : Continuous (fun s => ω (γ s) (deriv γ s)) := by
    unfold ω
    exact ((continuous_apply 0).comp hγ.continuous |>.mul ((continuous_apply 2).comp (hγ.continuous_deriv (by simp)))).add
      ((continuous_apply 1).comp hγ.continuous |>.mul ((continuous_apply 3).comp (hγ.continuous_deriv (by simp))))
  have hcont2 : Continuous (fun s => f s * Ω u (deriv γ s)) := by
    unfold Ω ω
    have hdγ := hγ.continuous_deriv (by simp)
    exact hf.continuous.mul (((continuous_const.mul ((continuous_apply 2).comp hdγ)).add
      (continuous_const.mul ((continuous_apply 3).comp hdγ))).sub
      ((((continuous_apply 0).comp hdγ).mul continuous_const).add
        (((continuous_apply 1).comp hdγ).mul continuous_const)))
  have hF1_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => f x * ω (γ x) u) := by
    unfold ω
    exact hf.mul ((((contDiff_apply ℝ ℝ 0).comp hγ).mul contDiff_const).add
      (((contDiff_apply ℝ ℝ 1).comp hγ).mul contDiff_const))
  have hF2_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => (1 / 2 : ℝ) * (f x) ^ 2 * ω u u) :=
    (contDiff_const.mul (hf.pow 2)).mul contDiff_const
  have hI1 : ∫ s in (0 : ℝ)..1, deriv (fun x => f x * ω (γ x) u) s = 0 :=
    integral_deriv_periodic hF1_cd (fun s => by rw [hfp s, hγp s])
  have hI2 : ∫ s in (0 : ℝ)..1, deriv (fun x => (1 / 2 : ℝ) * (f x) ^ 2 * ω u u) s = 0 :=
    integral_deriv_periodic hF2_cd (fun s => by rw [hfp s])
  simp_rw [h_expand]
  rw [intervalIntegral.integral_add
        (((hcont1.intervalIntegrable 0 1).add (hcont2.intervalIntegrable 0 1)).add
          ((hF1_cd.continuous_deriv (by simp)).intervalIntegrable 0 1))
        ((hF2_cd.continuous_deriv (by simp)).intervalIntegrable 0 1),
      hI2, add_zero,
      intervalIntegral.integral_add
        ((hcont1.intervalIntegrable 0 1).add (hcont2.intervalIntegrable 0 1))
        ((hF1_cd.continuous_deriv (by simp)).intervalIntegrable 0 1),
      hI1, add_zero,
      intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1)]

/-- Action is additive on symplectically orthogonal smooth 1-periodic loops. -/
lemma action_add_orth {α β : ℝ → V}
    (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hαp : ∀ s, α (s + 1) = α s)
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hβp : ∀ s, β (s + 1) = β s)
    (horth : ∀ s, Ω (α s) (deriv β s) = 0) :
    action (fun s => α s + β s) = action α + action β := by
  have hαd := hα.differentiable (by simp)
  have hβd := hβ.differentiable (by simp)
  have hsum_d := (hα.add hβ).differentiable (by simp)
  rw [action_eq_integral_ω hsum_d, action_eq_integral_ω hαd, action_eq_integral_ω hβd]
  have hderiv : ∀ s, deriv (fun s => α s + β s) s = deriv α s + deriv β s :=
    fun s => ((hαd s).hasDerivAt.add (hβd s).hasDerivAt).deriv
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => ω (β x) (α x)) := by
    unfold ω
    exact (((contDiff_apply ℝ ℝ 0).comp hβ).mul ((contDiff_apply ℝ ℝ 2).comp hα)).add
      (((contDiff_apply ℝ ℝ 1).comp hβ).mul ((contDiff_apply ℝ ℝ 3).comp hα))
  have h_expand : ∀ s, ω (α s + β s) (deriv (fun s => α s + β s) s) =
      ω (α s) (deriv α s) + ω (β s) (deriv β s) + deriv (fun x => ω (β x) (α x)) s := by
    intro s
    rw [hderiv s]
    have hd : HasDerivAt (fun x => ω (β x) (α x))
        (ω (deriv β s) (α s) + ω (β s) (deriv α s)) s := by
      unfold ω
      have h0 := (hasDerivAt_pi.mp (hβd s).hasDerivAt 0).mul (hasDerivAt_pi.mp (hαd s).hasDerivAt 2)
      have h1 := (hasDerivAt_pi.mp (hβd s).hasDerivAt 1).mul (hasDerivAt_pi.mp (hαd s).hasDerivAt 3)
      have hadd := h0.add h1
      have hval : deriv β s 0 * α s 2 + β s 0 * deriv α s 2 +
          (deriv β s 1 * α s 3 + β s 1 * deriv α s 3) =
          (deriv β s 0 * α s 2 + deriv β s 1 * α s 3) + (β s 0 * deriv α s 2 + β s 1 * deriv α s 3) := by ring
      rwa [hval] at hadd
    rw [hd.deriv]
    have h0 := horth s
    simp only [ω, Ω, Pi.add_apply] at h0 ⊢
    linarith
  have hcont_α : Continuous (fun s => ω (α s) (deriv α s)) := by
    unfold ω
    exact (((continuous_apply 0).comp hα.continuous).mul ((continuous_apply 2).comp (hα.continuous_deriv (by simp)))).add
      (((continuous_apply 1).comp hα.continuous).mul ((continuous_apply 3).comp (hα.continuous_deriv (by simp))))
  have hcont_β : Continuous (fun s => ω (β s) (deriv β s)) := by
    unfold ω
    exact (((continuous_apply 0).comp hβ.continuous).mul ((continuous_apply 2).comp (hβ.continuous_deriv (by simp)))).add
      (((continuous_apply 1).comp hβ.continuous).mul ((continuous_apply 3).comp (hβ.continuous_deriv (by simp))))
  have hI : ∫ s in (0 : ℝ)..1, deriv (fun x => ω (β x) (α x)) s = 0 :=
    integral_deriv_periodic hF_cd (fun s => by rw [hαp s, hβp s])
  simp_rw [h_expand]
  rw [intervalIntegral.integral_add
        ((hcont_α.intervalIntegrable 0 1).add (hcont_β.intervalIntegrable 0 1))
        ((hF_cd.continuous_deriv (by simp)).intervalIntegrable 0 1),
      hI, add_zero,
      intervalIntegral.integral_add (hcont_α.intervalIntegrable 0 1) (hcont_β.intervalIntegrable 0 1)]

/-- Phase shift `s ↦ γ (s + δ)` is action-preservingly isotopic to `γ`. -/
lemma isotopic_shift {γ : ℝ → V} (hγ : IsLoop γ) (δ : ℝ) :
    Isotopic γ (fun s => γ (s + δ)) := by
  have hγ_per_int : ∀ (k : ℤ) (s : ℝ), γ (s + k) = γ s := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [show s + ((n : ℤ) + 1 : ℤ) = (s + (n : ℤ)) + 1 by push_cast; ring, hγ.2.1, ih]
    | pred n ih =>
      intro s
      have := hγ.2.1 (s + (- (n : ℤ) - 1 : ℤ))
      rw [show s + (-(n : ℤ) - 1 : ℤ) + 1 = s + (-(n : ℤ) : ℤ) by push_cast; ring] at this
      rw [← this, ih]
  refine ⟨fun t s => γ (s + t * δ), ?_, ?_, ?_, ?_⟩
  · exact hγ.1.comp (contDiff_snd.add (contDiff_fst.mul contDiff_const))
  · ext s; simp
  · ext s; simp
  · intro t _
    have hloop : IsLoop (fun s => γ (s + t * δ)) := by
      refine ⟨hγ.1.comp (contDiff_id.add contDiff_const), ?_, ?_, ?_⟩
      · intro s; dsimp only; rw [show s + 1 + t * δ = (s + t * δ) + 1 by ring, hγ.2.1]
      · intro s₁ hs₁ s₂ hs₂ heq
        dsimp only at heq
        let a₁ := s₁ + t * δ - ⌊s₁ + t * δ⌋
        let a₂ := s₂ + t * δ - ⌊s₂ + t * δ⌋
        have ha₁ : a₁ ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        have ha₂ : a₂ ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        have hga₁ : γ a₁ = γ (s₁ + t * δ) := by
          have := hγ_per_int ⌊s₁ + t * δ⌋ a₁
          rw [show a₁ + (⌊s₁ + t * δ⌋ : ℝ) = s₁ + t * δ by simp [a₁]] at this
          exact this.symm
        have hga₂ : γ a₂ = γ (s₂ + t * δ) := by
          have := hγ_per_int ⌊s₂ + t * δ⌋ a₂
          rw [show a₂ + (⌊s₂ + t * δ⌋ : ℝ) = s₂ + t * δ by simp [a₂]] at this
          exact this.symm
        have haeq : a₁ = a₂ := hγ.2.2.1 a₁ ha₁ a₂ ha₂ (by rw [hga₁, hga₂, heq])
        have hdiff : s₁ - s₂ = (⌊s₁ + t * δ⌋ - ⌊s₂ + t * δ⌋ : ℤ) := by
          push_cast; linarith [show a₁ = a₂ from haeq]
        have hlt1 : |s₁ - s₂| < 1 := by
          rw [abs_lt]; constructor <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
        have hz : (⌊s₁ + t * δ⌋ - ⌊s₂ + t * δ⌋ : ℤ) = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |((⌊s₁ + t * δ⌋ - ⌊s₂ + t * δ⌋ : ℤ) : ℝ)| := by
            rw [← Int.cast_abs]
            exact_mod_cast Int.one_le_abs hne
          rw [← hdiff] at h1; linarith
        rw [hz, Int.cast_zero] at hdiff; linarith
      · intro s
        have hd : deriv (fun u => γ (u + t * δ)) s = deriv γ (s + t * δ) :=
          deriv_comp_add_const γ (t * δ) s
        rw [hd]; exact hγ.2.2.2 _
    refine ⟨hloop, ?_⟩
    rw [action_eq_integral_ω (hloop.1.differentiable (by simp)),
        action_eq_integral_ω (hγ.1.differentiable (by simp))]
    have hderiv_shift : ∀ s, deriv (fun u => γ (u + t * δ)) s = deriv γ (s + t * δ) :=
      fun s => deriv_comp_add_const γ (t * δ) s
    simp_rw [hderiv_shift]
    have hper_f : Function.Periodic (fun s => ω (γ s) (deriv γ s)) 1 := by
      intro s
      dsimp only
      have hd1 : deriv γ (s + 1) = deriv γ s := by
        have h1 : (fun u => γ (u + 1)) = γ := funext hγ.2.1
        have := congr_arg (fun g => deriv g s) h1
        simpa [deriv_comp_add_const] using this
      rw [hγ.2.1 s, hd1]
    have hcont_f : Continuous (fun s => ω (γ s) (deriv γ s)) := by
      unfold ω
      exact (((continuous_apply 0).comp hγ.1.continuous).mul ((continuous_apply 2).comp (hγ.1.continuous_deriv (by simp)))).add
        (((continuous_apply 1).comp hγ.1.continuous).mul ((continuous_apply 3).comp (hγ.1.continuous_deriv (by simp))))
    rw [intervalIntegral.integral_comp_add_right (fun s => ω (γ s) (deriv γ s)) (t * δ)]
    simpa [zero_add, add_comm] using hper_f.intervalIntegral_add_eq (t * δ) 0

/-- Nonlinear symplectic shear `z ↦ z + t • h(Ω(v, z)) • v` preserves `IsLoop` and `action`. -/
lemma isotopic_shear {γ : ℝ → V} (hγ : IsLoop γ) (v : V)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    Isotopic γ (fun s => γ s + h (Ω v (γ s)) • v) := by
  let f : ℝ → ℝ := fun s => h (Ω v (γ s))
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    refine hh.comp ?_
    unfold Ω ω
    exact ((contDiff_const.mul ((contDiff_apply ℝ ℝ 2).comp hγ.1)).add
      (contDiff_const.mul ((contDiff_apply ℝ ℝ 3).comp hγ.1))).sub
      ((((contDiff_apply ℝ ℝ 0).comp hγ.1).mul contDiff_const).add
        (((contDiff_apply ℝ ℝ 1).comp hγ.1).mul contDiff_const))
  have hf_per : ∀ s, f (s + 1) = f s := fun s => by simp [f, hγ.2.1 s]
  have hΩ_inv : ∀ t s, Ω v (γ s + (t * f s) • v) = Ω v (γ s) := by
    intro t s; rw [Ω_add_right, Ω_smul_right, Ω_self, mul_zero, add_zero]
  refine ⟨fun t s => γ s + (t * f s) • v, ?_, ?_, ?_, ?_⟩
  · exact (hγ.1.comp contDiff_snd).add ((contDiff_fst.mul (hf_cd.comp contDiff_snd)).smul contDiff_const)
  · ext s i; simp [f]
  · ext s i; simp [f]
  · intro t _
    have hloop : IsLoop (fun s => γ s + (t * f s) • v) := by
      refine ⟨hγ.1.add ((contDiff_const.mul hf_cd).smul contDiff_const), ?_, ?_, ?_⟩
      · intro s; dsimp only; rw [hγ.2.1 s, hf_per s]
      · intro s₁ hs₁ s₂ hs₂ heq
        dsimp only at heq
        have hΩeq : Ω v (γ s₁) = Ω v (γ s₂) := by
          rw [← hΩ_inv t s₁, ← hΩ_inv t s₂, heq]
        have hfeq : f s₁ = f s₂ := by simp [f, hΩeq]
        rw [hfeq] at heq
        exact hγ.2.2.1 s₁ hs₁ s₂ hs₂ (add_right_cancel heq)
      · intro s h0
        have hγd := hγ.1.differentiable (by simp)
        have hfd := hf_cd.differentiable (by simp)
        have hd_sum : deriv (fun u => γ u + (t * f u) • v) s = deriv γ s + (t * deriv f s) • v := by
          exact ((hγd s).hasDerivAt.fun_add (((hfd s).hasDerivAt.const_mul t).smul_const v)).deriv
        rw [hd_sum] at h0
        have hΩ0 : Ω v (deriv γ s) = 0 := by
          have := congr_arg (Ω v) h0
          rw [Ω_add_right, Ω_smul_right, Ω_self, mul_zero, add_zero,
              show Ω v 0 = 0 by simp [Ω, ω]] at this
          exact this
        have hdf0 : deriv f s = 0 := by
          have hΩγ : HasDerivAt (fun u => Ω v (γ u)) (Ω v (deriv γ s)) s := by
            unfold Ω ω
            have d0 := hasDerivAt_pi.mp (hγd s).hasDerivAt 0
            have d1 := hasDerivAt_pi.mp (hγd s).hasDerivAt 1
            have d2 := hasDerivAt_pi.mp (hγd s).hasDerivAt 2
            have d3 := hasDerivAt_pi.mp (hγd s).hasDerivAt 3
            exact ((d2.const_mul (v 0)).fun_add (d3.const_mul (v 1))).fun_sub
              ((d0.mul_const (v 2)).fun_add (d1.mul_const (v 3)))
          have hdf : HasDerivAt f (deriv h (Ω v (γ s)) * Ω v (deriv γ s)) s :=
            (hh.differentiable (by simp) (Ω v (γ s))).hasDerivAt.comp s hΩγ
          rw [hdf.deriv, hΩ0, mul_zero]
        rw [hdf0, mul_zero, zero_smul, add_zero] at h0
        exact hγ.2.2.2 s h0
    refine ⟨hloop, ?_⟩
    rw [action_add_smul hγ.1 hγ.2.1 (contDiff_const.mul hf_cd) (fun s => by simp [hf_per s]) v]
    suffices hint : ∫ s in (0 : ℝ)..1, (t * f s) * Ω v (deriv γ s) = 0 by rw [hint, add_zero]
    let H : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, h u
    have hH_deriv : ∀ x, HasDerivAt H (h x) x :=
      fun x => intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable 0 x)
        (hh.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hh.continuous.continuousAt
    have hγd := hγ.1.differentiable (by simp)
    have hcomp_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => t * H (Ω v (γ x))) ((t * f s) * Ω v (deriv γ s)) s := by
      intro s _
      have hΩγ : HasDerivAt (fun u => Ω v (γ u)) (Ω v (deriv γ s)) s := by
        unfold Ω ω
        have d0 := hasDerivAt_pi.mp (hγd s).hasDerivAt 0
        have d1 := hasDerivAt_pi.mp (hγd s).hasDerivAt 1
        have d2 := hasDerivAt_pi.mp (hγd s).hasDerivAt 2
        have d3 := hasDerivAt_pi.mp (hγd s).hasDerivAt 3
        exact ((d2.const_mul (v 0)).fun_add (d3.const_mul (v 1))).fun_sub
          ((d0.mul_const (v 2)).fun_add (d1.mul_const (v 3)))
      have hcomp := ((hH_deriv (Ω v (γ s))).comp s hΩγ).const_mul t
      have hval : t * (h (Ω v (γ s)) * Ω v (deriv γ s)) = (t * f s) * Ω v (deriv γ s) := by
        dsimp only [f]; ring
      rwa [hval] at hcomp
    have hcont_int : IntervalIntegrable (fun s => (t * f s) * Ω v (deriv γ s)) volume 0 1 := by
      refine ((continuous_const.mul hf_cd.continuous).mul ?_).intervalIntegrable 0 1
      unfold Ω ω
      have hdγ := hγ.1.continuous_deriv (by simp)
      exact ((continuous_const.mul ((continuous_apply 2).comp hdγ)).add
        (continuous_const.mul ((continuous_apply 3).comp hdγ))).sub
        ((((continuous_apply 0).comp hdγ).mul continuous_const).add
          (((continuous_apply 1).comp hdγ).mul continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hcont_int]
    have h1 := hγ.2.1 0; simp only [zero_add] at h1
    rw [h1, sub_self]

/-! ### Section 3: Measure-zero secant & tangent avoidance -/

/-- Secant cone of `γ` padded to `ℝ⁴ → ℝ⁴`. -/
def secantMap (γ : ℝ → V) (p : V) : V := (p 2) • (γ (p 0) - γ (p 1))

/-- Tangent cone of `γ` padded to `ℝ⁴ → ℝ⁴`. -/
def tangentMap (γ : ℝ → V) (p : V) : V := (p 1) • deriv γ (p 0)

lemma volume_range_eq_zero_of_const_coord3 {F : V → V} (hF : Differentiable ℝ F)
    (hconst : ∀ p : V, ∀ r : ℝ, F (Function.update p 3 r) = F p) :
    volume (Set.range F) = 0 := by
  rw [← Set.image_univ]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun p => fderiv ℝ F p) (fun p _ => (hF p).hasFDerivAt.hasFDerivWithinAt) ?_
  intro p _
  have he3 : (fderiv ℝ F p) (Pi.single 3 (1 : ℝ)) = 0 := by
    have hline : (fun r : ℝ => F (p + r • Pi.single 3 (1 : ℝ))) = fun _ => F p := by
      ext r
      have heq : p + r • Pi.single 3 (1 : ℝ) = Function.update p 3 (p 3 + r) := by
        ext i; fin_cases i <;> simp
      rw [heq, hconst]
    have hd1 : HasDerivAt (fun r : ℝ => F (p + r • Pi.single 3 (1 : ℝ)))
        ((fderiv ℝ F p) (Pi.single 3 (1 : ℝ))) 0 := by
      have hlin : HasDerivAt (fun r : ℝ => p + r • Pi.single 3 (1 : ℝ)) (Pi.single 3 (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 3 (1 : ℝ))).const_add p
      have hfp0 : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • Pi.single 3 (1 : ℝ)) := by
        simpa using (hF p).hasFDerivAt
      exact hfp0.comp_hasDerivAt 0 hlin
    have hd2 : HasDerivAt (fun _ : ℝ => F p) 0 0 := hasDerivAt_const 0 (F p)
    rw [hline] at hd1
    exact hd1.unique hd2
  have hne : (Pi.single 3 (1 : ℝ) : V) ≠ 0 := by
    intro h; have := congr_fun h 3; simp at this
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (Submodule.ne_bot_iff _ |>.mpr ⟨Pi.single 3 1, he3, hne⟩)

lemma volume_range_secantMap_zero {γ : ℝ → V} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) :
    volume (Set.range (secantMap γ)) = 0 := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (secantMap γ) := by
    unfold secantMap
    exact (contDiff_apply ℝ ℝ 2).smul
      ((hγ.comp (contDiff_apply ℝ ℝ 0)).sub (hγ.comp (contDiff_apply ℝ ℝ 1)))
  refine volume_range_eq_zero_of_const_coord3 (hcd.differentiable (by simp)) ?_
  intro p r; simp [secantMap]

lemma volume_range_tangentMap_zero {γ : ℝ → V} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) :
    volume (Set.range (tangentMap γ)) = 0 := by
  have hdγ : ContDiff ℝ (⊤ : ℕ∞) (deriv γ) := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) + 1) γ := by simpa using hγ
    exact h1.deriv'
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (tangentMap γ) := by
    unfold tangentMap
    exact (contDiff_apply ℝ ℝ 1).smul (hdγ.comp (contDiff_apply ℝ ℝ 0))
  refine volume_range_eq_zero_of_const_coord3 (hcd.differentiable (by simp)) ?_
  intro p r; simp [tangentMap]

/-- Any direction `u` avoiding `range (secantMap γ)` and `range (tangentMap γ)` allows linear
deformation `γ + t f • u` whenever `∫₀¹ f Ω(u, γ') = 0`. -/
lemma isotopic_add_smul {γ : ℝ → V} (hγ : IsLoop γ) {u : V}
    (hsec : u ∉ Set.range (secantMap γ)) (htan : u ∉ Set.range (tangentMap γ))
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfp : ∀ s, f (s + 1) = f s)
    (hzero : ∫ s in (0 : ℝ)..1, f s * Ω u (deriv γ s) = 0) :
    Isotopic γ (fun s => γ s + f s • u) := by
  refine ⟨fun t s => γ s + (t * f s) • u, ?_, ?_, ?_, ?_⟩
  · exact (hγ.1.comp contDiff_snd).add ((contDiff_fst.mul (hf.comp contDiff_snd)).smul contDiff_const)
  · ext s; simp
  · ext s; simp
  · intro t _
    refine ⟨⟨hγ.1.add ((contDiff_const.mul hf).smul contDiff_const), ?_, ?_, ?_⟩, ?_⟩
    · intro s; dsimp only; rw [hγ.2.1 s, hfp s]
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      by_contra hne
      have hγne : γ s₁ - γ s₂ ≠ 0 := sub_ne_zero.mpr (fun h => hne (hγ.2.2.1 s₁ hs₁ s₂ hs₂ h))
      have hdiff : γ s₁ - γ s₂ = (t * f s₂ - t * f s₁) • u := by
        ext i; have := congr_fun heq i; simp at this ⊢; linarith
      have hc : t * f s₂ - t * f s₁ ≠ 0 := by
        intro hc; rw [hc, zero_smul] at hdiff; exact hγne hdiff
      apply hsec
      refine ⟨![s₁, s₂, (t * f s₂ - t * f s₁)⁻¹, 0], ?_⟩
      simp only [secantMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hdiff, inv_smul_smul₀ hc]
    · intro s h0
      have hγd := hγ.1.differentiable (by simp)
      have hfd := hf.differentiable (by simp)
      have hd : deriv (fun u_1 => γ u_1 + (t * f u_1) • u) s = deriv γ s + (t * deriv f s) • u :=
        ((hγd s).hasDerivAt.fun_add (((hfd s).hasDerivAt.const_mul t).smul_const u)).deriv
      rw [hd] at h0
      have hc : -(t * deriv f s) ≠ 0 := by
        intro hc
        have h0' : t * deriv f s = 0 := by linarith
        rw [h0', zero_smul, add_zero] at h0
        exact hγ.2.2.2 s h0
      have hvec : deriv γ s = (-(t * deriv f s)) • u := by
        ext i; have := congr_fun h0 i; simp at this ⊢; linarith
      apply htan
      refine ⟨![s, (-(t * deriv f s))⁻¹, 0, 0], ?_⟩
      simp only [tangentMap, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hvec, inv_smul_smul₀ hc]
    · rw [action_add_smul hγ.1 hγ.2.1 (contDiff_const.mul hf) (fun s => by simp [hfp s]) u]
      have : (fun s => (t * f s) * Ω u (deriv γ s)) = fun s => t * (f s * Ω u (deriv γ s)) := by
        ext s; ring
      rw [this, intervalIntegral.integral_const_mul, hzero, mul_zero, add_zero]

/-! ### Section 4: Measure-zero subspace helpers and ball avoidance -/

lemma volume_submodule_zero (S : Submodule ℝ V) (hS : S ≠ ⊤) : volume (S : Set V) = 0 :=
  Measure.addHaar_submodule volume S hS

lemma exists_in_ball_avoiding {w₀ : V} {ε : ℝ} (hε : 0 < ε) {Z : Set V} (hZ : volume Z = 0) :
    ∃ u ∈ Metric.ball w₀ ε, u ∉ Z := by
  by_contra h
  push_neg at h
  have hsub : Metric.ball w₀ ε ⊆ Z := fun u hu => h u hu
  have hpos : 0 < volume (Metric.ball w₀ ε) := Metric.measure_ball_pos volume w₀ hε
  have hle : volume (Metric.ball w₀ ε) ≤ 0 := hZ ▸ measure_mono hsub
  exact not_le_of_gt hpos hle

lemma exists_avoiding {Z : Set V} (hZ : volume Z = 0) : ∃ u : V, u ∉ Z := by
  obtain ⟨u, _, hu⟩ := exists_in_ball_avoiding (w₀ := 0) one_pos hZ
  exact ⟨u, hu⟩

/-- Linear map `u ↦ Ω u w`. -/
def omegaLeft (w : V) : V →ₗ[ℝ] ℝ where
  toFun u := Ω u w
  map_add' u₁ u₂ := Ω_add_left u₁ u₂ w
  map_smul' c u := by simp [Ω_smul_left]

lemma volume_ker_omegaLeft_zero {w : V} (hw : w ≠ 0) :
    volume {u : V | Ω u w = 0} = 0 := by
  have hne : LinearMap.ker (omegaLeft w) ≠ ⊤ := by
    intro htop
    apply hw
    rw [← Ω_eq_zero_iff]
    intro u
    have hu : u ∈ LinearMap.ker (omegaLeft w) := htop ▸ Submodule.mem_top
    have h0 : Ω u w = 0 := hu
    rw [Ω_skew]; exact neg_eq_zero.mpr h0
  exact volume_submodule_zero (LinearMap.ker (omegaLeft w)) hne

lemma finrank_span_pair_le_two (v w : V) :
    Module.finrank ℝ (Submodule.span ℝ ({v, w} : Set V)) ≤ 2 := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({v, w} : Set V)) ≤ ({v, w} : Set V).toFinset.card :=
    finrank_span_le_card ({v, w} : Set V)
  have h2 : ({v, w} : Set V).toFinset.card ≤ 2 := by
    simpa using Finset.card_le_two (a := v) (b := w)
  omega

lemma finrank_ker_omegaLeft {u : V} (hu : u ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (omegaLeft u)) = 3 := by
  have hrt := LinearMap.finrank_range_add_finrank_ker (omegaLeft u)
  rw [Module.finrank_fin_fun] at hrt
  have hne : LinearMap.range (omegaLeft u) ≠ ⊥ := by
    intro hbot; apply hu; rw [← Ω_eq_zero_iff]; intro x
    have hm : omegaLeft u x ∈ LinearMap.range (omegaLeft u) := ⟨x, rfl⟩
    rw [hbot] at hm
    have h0 : Ω x u = 0 := hm
    rw [Ω_skew]; exact neg_eq_zero.mpr h0
  have hle1 : Module.finrank ℝ (LinearMap.range (omegaLeft u)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (omegaLeft u))
  have hpos : 0 < Module.finrank ℝ (LinearMap.range (omegaLeft u)) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  omega

lemma volume_span_pair_zero (v w : V) :
    volume (Submodule.span ℝ ({v, w} : Set V) : Set V) = 0 := by
  apply volume_submodule_zero
  intro htop
  have hcard : Module.finrank ℝ (Submodule.span ℝ ({v, w} : Set V)) = 4 := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hle := finrank_span_pair_le_two v w
  omega

/-! ### Section 5: Standard ellipses and isotopy to `modelLoop` -/

/-- Standard trigonometric ellipse `s ↦ cos(2πs) v + sin(2πs) w`. -/
def ellipse (v w : V) (s : ℝ) : V :=
  Real.cos (2 * π * s) • v + Real.sin (2 * π * s) • w

lemma ellipse_contDiff (v w : V) : ContDiff ℝ (⊤ : ℕ∞) (ellipse v w) :=
  ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

lemma ellipse_periodic (v w : V) (s : ℝ) : ellipse v w (s + 1) = ellipse v w s := by
  simp only [ellipse, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma ellipse_deriv (v w : V) (s : ℝ) :
    deriv (ellipse v w) s = (-2 * π * Real.sin (2 * π * s)) • v + (2 * π * Real.cos (2 * π * s)) • w := by
  have hc : HasDerivAt (fun u => Real.cos (2 * π * u)) (-Real.sin (2 * π * s) * (2 * π)) s := by
    have hlin : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * π)
    exact (Real.hasDerivAt_cos (2 * π * s)).comp s hlin
  have hs : HasDerivAt (fun u => Real.sin (2 * π * u)) (Real.cos (2 * π * s) * (2 * π)) s := by
    have hlin : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * π)
    exact (Real.hasDerivAt_sin (2 * π * s)).comp s hlin
  have h : HasDerivAt (ellipse v w)
      ((-Real.sin (2 * π * s) * (2 * π)) • v + (Real.cos (2 * π * s) * (2 * π)) • w) s :=
    (hc.smul_const v).fun_add (hs.smul_const w)
  rw [h.deriv]
  ext i; simp; ring

/-- Linear independence of two vectors `v, w` in elementary form. -/
def LinIndep2 (v w : V) : Prop :=
  ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0

lemma linIndep2_symm {v w : V} (h : LinIndep2 v w) : LinIndep2 w v := by
  intro a b hab
  have := h b a (by rw [add_comm]; exact hab)
  exact ⟨this.2, this.1⟩

lemma linIndep2_ne_left {v w : V} (h : LinIndep2 v w) : v ≠ 0 := by
  intro hv; have := h 1 0 (by simp [hv]); linarith

lemma linIndep2_ne_right {v w : V} (h : LinIndep2 v w) : w ≠ 0 :=
  linIndep2_ne_left (linIndep2_symm h)

lemma cos_sin_eq_of_Ico {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ico (0 : ℝ) 1) (hs₂ : s₂ ∈ Ico (0 : ℝ) 1)
    (hc : Real.cos (2 * π * s₁) = Real.cos (2 * π * s₂))
    (hs : Real.sin (2 * π * s₁) = Real.sin (2 * π * s₂)) : s₁ = s₂ := by
  have hexp : Complex.exp ((2 * π * s₁ : ℝ) * Complex.I) =
      Complex.exp ((2 * π * s₂ : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨k, hk⟩
  have hre : 2 * π * s₁ = 2 * π * s₂ + k * (2 * π) := by
    have := congr_arg Complex.im hk
    simp at this
    linarith
  have hpi : 2 * π ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hsdiff : s₁ - s₂ = (k : ℝ) := by
    have : (2 * π) * (s₁ - s₂ - (k : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hpi
    · linarith
  have hlt1 : |s₁ - s₂| < 1 := by
    rw [abs_lt]; constructor <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    rw [← hsdiff] at h1; linarith
  rw [hk0, Int.cast_zero] at hsdiff; linarith

lemma isLoop_ellipse {v w : V} (hli : LinIndep2 v w) : IsLoop (ellipse v w) := by
  refine ⟨ellipse_contDiff v w, ellipse_periodic v w, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have h0 : (Real.cos (2 * π * s₁) - Real.cos (2 * π * s₂)) • v +
        (Real.sin (2 * π * s₁) - Real.sin (2 * π * s₂)) • w = 0 := by
      ext i
      have := congr_fun heq i
      simp only [ellipse, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linarith
    obtain ⟨hc, hs⟩ := hli _ _ h0
    exact cos_sin_eq_of_Ico hs₁ hs₂ (sub_eq_zero.mp hc) (sub_eq_zero.mp hs)
  · intro s h0
    rw [ellipse_deriv] at h0
    obtain ⟨hs, hc⟩ := hli _ _ h0
    have hpi : 2 * π ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hs0 : Real.sin (2 * π * s) = 0 := by
      have hmul : (-(2 * π)) * Real.sin (2 * π * s) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hpi)
    have hc0 : Real.cos (2 * π * s) = 0 := (mul_eq_zero.mp hc).resolve_left hpi
    have h1 := Real.sin_sq_add_cos_sq (2 * π * s)
    rw [hs0, hc0] at h1; norm_num at h1

lemma integral_cos_sq : ∫ s in (0 : ℝ)..1, Real.cos (2 * π * s) ^ 2 = 1 / 2 := by
  have h : ∀ s : ℝ, Real.cos (2 * π * s) ^ 2 =
      1 / 2 + deriv (fun x => Real.sin (4 * π * x) / (8 * π)) s := by
    intro s
    have hd : HasDerivAt (fun x => Real.sin (4 * π * x) / (8 * π))
        (Real.cos (4 * π * s) / 2) s := by
      have hlin : HasDerivAt (fun x : ℝ => 4 * π * x) (4 * π) s := by
        simpa using (hasDerivAt_id s).const_mul (4 * π)
      have h1 := (Real.hasDerivAt_sin (4 * π * s)).comp s hlin
      have h2 := h1.div_const (8 * π)
      have hval : Real.cos (4 * π * s) * (4 * π) / (8 * π) = Real.cos (4 * π * s) / 2 := by
        have hpi : π ≠ 0 := Real.pi_ne_zero
        field_simp; ring
      rwa [hval] at h2
    rw [hd.deriv]
    have h2 : Real.cos (4 * π * s) = 2 * Real.cos (2 * π * s) ^ 2 - 1 := by
      rw [show 4 * π * s = 2 * (2 * π * s) by ring, Real.cos_two_mul]
    linarith
  simp_rw [h]
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => Real.sin (4 * π * x) / (8 * π)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const (8 * π)
  have hper : ∀ s, Real.sin (4 * π * (s + 1)) / (8 * π) = Real.sin (4 * π * s) / (8 * π) := by
    intro s
    have : 4 * π * (s + 1) = (4 * π * s + 2 * π) + 2 * π := by ring
    rw [this, Real.sin_add_two_pi, Real.sin_add_two_pi]
  rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hF_cd.continuous_deriv (by simp)).intervalIntegrable 0 1),
      integral_deriv_periodic hF_cd hper, add_zero]
  simp

lemma integral_sin_sq : ∫ s in (0 : ℝ)..1, Real.sin (2 * π * s) ^ 2 = 1 / 2 := by
  have h : ∀ s : ℝ, Real.sin (2 * π * s) ^ 2 = 1 - Real.cos (2 * π * s) ^ 2 :=
    fun s => by linarith [Real.sin_sq_add_cos_sq (2 * π * s)]
  simp_rw [h]
  have hci : IntervalIntegrable (fun s : ℝ => Real.cos (2 * π * s) ^ 2) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const hci, integral_cos_sq]
  norm_num

lemma integral_cos_mul_sin : ∫ s in (0 : ℝ)..1, Real.cos (2 * π * s) * Real.sin (2 * π * s) = 0 := by
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => Real.sin (2 * π * x) ^ 2 / (4 * π)) :=
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2).div_const (4 * π)
  have h : ∀ s : ℝ, Real.cos (2 * π * s) * Real.sin (2 * π * s) =
      deriv (fun x => Real.sin (2 * π * x) ^ 2 / (4 * π)) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * π)
    have hsin : HasDerivAt (fun x => Real.sin (2 * π * x)) (Real.cos (2 * π * s) * (2 * π)) s :=
      (Real.hasDerivAt_sin (2 * π * s)).comp s hlin
    have hsq : HasDerivAt (fun x => Real.sin (2 * π * x) ^ 2)
        (Real.cos (2 * π * s) * (2 * π) * Real.sin (2 * π * s) +
          Real.sin (2 * π * s) * (Real.cos (2 * π * s) * (2 * π))) s := by
      simpa only [sq] using hsin.fun_mul hsin
    have hd := hsq.div_const (4 * π)
    rw [hd.deriv]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  simp_rw [h]
  exact integral_deriv_periodic hF_cd (fun s => by
    simp only [mul_add, mul_one, Real.sin_add_two_pi])

lemma action_ellipse (v w : V) : action (ellipse v w) = π * Ω v w := by
  rw [action_eq_integral_ω ((ellipse_contDiff v w).differentiable (by simp))]
  have hexp : ∀ s, ω (ellipse v w s) (deriv (ellipse v w) s) =
      (2 * π * ω v w) * Real.cos (2 * π * s) ^ 2 +
      (-2 * π * ω w v) * Real.sin (2 * π * s) ^ 2 +
      (2 * π * (ω w w - ω v v)) * (Real.cos (2 * π * s) * Real.sin (2 * π * s)) := by
    intro s
    rw [ellipse_deriv]
    simp only [ellipse, ω, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hexp]
  have hc1 : IntervalIntegrable (fun s => (2 * π * ω v w) * Real.cos (2 * π * s) ^ 2) volume 0 1 :=
    (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable 0 1
  have hc2 : IntervalIntegrable (fun s => (-2 * π * ω w v) * Real.sin (2 * π * s) ^ 2) volume 0 1 :=
    (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable 0 1
  have hc3 : IntervalIntegrable (fun s => (2 * π * (ω w w - ω v v)) * (Real.cos (2 * π * s) * Real.sin (2 * π * s))) volume 0 1 :=
    (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hc1.add hc2) hc3,
      intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cos_sq, integral_sin_sq, integral_cos_mul_sin]
  unfold Ω; ring

/-- Standard model loop of action `A`: `ellipse e₀ (e₁ + (A / π) e₂)`. -/
def modelLoop (A : ℝ) : ℝ → V :=
  ellipse (Pi.single 0 1) (Pi.single 1 1 + (A / π) • Pi.single 2 1)

lemma linIndep2_model (A : ℝ) :
    LinIndep2 (Pi.single 0 (1 : ℝ)) (Pi.single 1 1 + (A / π) • Pi.single 2 1) := by
  intro a b h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  simp at h0 h1
  exact ⟨h0, h1⟩

lemma action_modelLoop (A : ℝ) : action (modelLoop A) = A := by
  unfold modelLoop
  rw [action_ellipse]
  have hΩ : Ω (Pi.single 0 (1 : ℝ)) (Pi.single 1 1 + (A / π) • Pi.single 2 1) = A / π := by
    simp [Ω, ω]
  rw [hΩ, mul_div_cancel₀ A Real.pi_ne_zero]

/-- Move `w → w'` linearly while keeping `v` fixed, when `Ω v w' = Ω v w` and `w' ∉ span {v, w}`. -/
lemma isotopic_ellipse_move_right {v w w' : V} (hli : LinIndep2 v w)
    (hΩ : Ω v w' = Ω v w) (hnot : w' ∉ Submodule.span ℝ ({v, w} : Set V)) :
    Isotopic (ellipse v w) (ellipse v w') := by
  refine ⟨fun t s => ellipse v ((1 - t) • w + t • w') s, ?_, ?_, ?_, ?_⟩
  · unfold ellipse
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.cos (2 * π * p.2) • v) :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).smul contDiff_const
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.sin (2 * π * p.2) • ((1 - p.1) • w + p.1 • w')) :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).smul
        (((contDiff_const.sub contDiff_fst).smul contDiff_const).add (contDiff_fst.smul contDiff_const))
    exact h1.add h2
  · ext s i; simp [ellipse]
  · ext s i; simp [ellipse]
  · intro t ht
    have hli_t : LinIndep2 v ((1 - t) • w + t • w') := by
      intro a b hab
      by_cases hbt : b * t = 0
      · rcases mul_eq_zero.mp hbt with rfl | rfl
        · simp only [zero_smul, add_zero] at hab
          exact ⟨(hli a 0 (by simpa using hab)).1, rfl⟩
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at hab
          exact hli a b hab
      · exfalso; apply hnot
        have hw' : w' = (-(a / (b * t))) • v + (-(b * (1 - t) / (b * t))) • w := by
          ext i
          have hi := congr_fun hab i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          have hlin : (b * t) * w' i = -(a * v i + b * (1 - t) * w i) := by linarith
          calc w' i = (b * t) * w' i / (b * t) := (mul_div_cancel_left₀ _ hbt).symm
            _ = -(a * v i + b * (1 - t) * w i) / (b * t) := by rw [hlin]
            _ = -(a / (b * t)) * v i + -(b * (1 - t) / (b * t)) * w i := by ring
        rw [hw']
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    refine ⟨isLoop_ellipse hli_t, ?_⟩
    rw [action_ellipse, action_ellipse, Ω_add_right, Ω_smul_right, Ω_smul_right, hΩ]
    ring

lemma isotopic_ellipse_shift_half {v w : V} (hli : LinIndep2 v w) :
    Isotopic (ellipse v w) (ellipse (-v) (-w)) := by
  have h := isotopic_shift (isLoop_ellipse hli) (1 / 2)
  convert h using 1
  ext s i
  simp only [ellipse, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  have hc : Real.cos (2 * π * (s + 1 / 2)) = -Real.cos (2 * π * s) := by
    rw [show 2 * π * (s + 1 / 2) = 2 * π * s + π by ring, Real.cos_add_pi]
  have hs : Real.sin (2 * π * (s + 1 / 2)) = -Real.sin (2 * π * s) := by
    rw [show 2 * π * (s + 1 / 2) = 2 * π * s + π by ring, Real.sin_add_pi]
  rw [hc, hs]; ring

lemma isotopic_ellipse_shift_quarter {v w : V} (hli : LinIndep2 v w) :
    Isotopic (ellipse v w) (ellipse w (-v)) := by
  have h := isotopic_shift (isLoop_ellipse hli) (1 / 4)
  convert h using 1
  ext s i
  simp only [ellipse, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  have hc : Real.cos (2 * π * (s + 1 / 4)) = -Real.sin (2 * π * s) := by
    rw [show 2 * π * (s + 1 / 4) = 2 * π * s + π / 2 by ring, Real.cos_add_pi_div_two]
  have hs : Real.sin (2 * π * (s + 1 / 4)) = Real.cos (2 * π * s) := by
    rw [show 2 * π * (s + 1 / 4) = 2 * π * s + π / 2 by ring, Real.sin_add_pi_div_two]
  rw [hc, hs]; ring

lemma isotopic_ellipse_move_left {v v' w : V} (hli : LinIndep2 v w)
    (hΩ : Ω v' w = Ω v w) (hnot : v' ∉ Submodule.span ℝ ({v, w} : Set V)) :
    Isotopic (ellipse v w) (ellipse v' w) := by
  have h1 := isotopic_ellipse_shift_quarter hli
  have hli' : LinIndep2 w (-v) := by
    intro a b hab
    have := hli (-b) a (by ext i; have := congr_fun hab i; simp at this ⊢; linarith)
    exact ⟨this.2, by linarith [this.1]⟩
  have hΩ' : Ω w (-v') = Ω w (-v) := by rw [Ω_neg_right, Ω_neg_right, Ω_skew w v', Ω_skew w v, hΩ]
  have hnot' : -v' ∉ Submodule.span ℝ ({w, -v} : Set V) := by
    intro hmem; apply hnot
    have hsub : Submodule.span ℝ ({w, -v} : Set V) ≤ Submodule.span ℝ ({v, w} : Set V) := by
      rw [Submodule.span_le]
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    simpa using Submodule.neg_mem _ (hsub hmem)
  have h2 := isotopic_ellipse_move_right hli' hΩ' hnot'
  have hli'' : LinIndep2 w (-v') := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb; simp only [zero_smul, add_zero] at hab
      have hw0 : w ≠ 0 := linIndep2_ne_right hli
      exact ⟨(smul_eq_zero.mp hab).resolve_right hw0, rfl⟩
    · exfalso; apply hnot
      have hv' : v' = (a / b) • w := by
        ext i; have := congr_fun hab i; simp at this ⊢
        have hl : b * v' i = a * w i := by linarith
        calc v' i = b * v' i / b := (mul_div_cancel_left₀ _ hb).symm
          _ = a * w i / b := by rw [hl]
          _ = a / b * w i := by ring
      rw [hv']; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h3 := isotopic_ellipse_shift_quarter hli''
  have hli3 : LinIndep2 (-v') (-w) := by
    intro a b hab
    have := hli'' (-b) a (by ext i; have := congr_fun hab i; simp at this ⊢; linarith)
    exact ⟨this.2, by linarith [this.1]⟩
  have h4 := isotopic_ellipse_shift_half hli3
  simpa only [neg_neg] using h1.trans (h2.trans (h3.trans h4))

lemma isotopic_ellipse_scale {v w : V} (hli : LinIndep2 v w) {r : ℝ} (hr : 0 < r) :
    Isotopic (ellipse v w) (ellipse (r • v) (r⁻¹ • w)) := by
  let c : ℝ → ℝ := fun t => Real.exp (t * Real.log r)
  have hc_cd : ContDiff ℝ (⊤ : ℕ∞) c :=
    Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)
  have hc_pos : ∀ t : ℝ, 0 < c t := fun t => Real.exp_pos _
  refine ⟨fun t s => ellipse (c t • v) ((c t)⁻¹ • w) s, ?_, ?_, ?_, ?_⟩
  · unfold ellipse
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.cos (2 * π * p.2) • (c p.1 • v)) :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).smul
        ((hc_cd.comp contDiff_fst).smul contDiff_const)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.sin (2 * π * p.2) • ((c p.1)⁻¹ • w)) :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).smul
        (((hc_cd.comp contDiff_fst).inv (fun p => (hc_pos p.1).ne')).smul contDiff_const)
    exact h1.add h2
  · ext s i; simp [c, ellipse]
  · ext s i; simp [c, ellipse, Real.exp_log hr]
  · intro t _
    have hli_t : LinIndep2 (c t • v) ((c t)⁻¹ • w) := by
      intro a b hab
      have h' : (a * c t) • v + (b * (c t)⁻¹) • w = 0 := by
        simpa [mul_smul] using hab
      obtain ⟨ha, hb⟩ := hli _ _ h'
      exact ⟨(mul_eq_zero.mp ha).resolve_right (hc_pos t).ne',
        (mul_eq_zero.mp hb).resolve_right (inv_ne_zero (hc_pos t).ne')⟩
    refine ⟨isLoop_ellipse hli_t, ?_⟩
    rw [action_ellipse, action_ellipse, Ω_smul_left, Ω_smul_right]
    have hcne : c t ≠ 0 := (hc_pos t).ne'
    field_simp [hcne]

lemma isotopic_ellipse_add_right {v w : V} (hli : LinIndep2 v w) (k : ℝ) :
    Isotopic (ellipse v w) (ellipse v (w + k • v)) := by
  refine ⟨fun t s => ellipse v (w + (t * k) • v) s, ?_, ?_, ?_, ?_⟩
  · unfold ellipse
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.cos (2 * π * p.2) • v) :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).smul contDiff_const
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.sin (2 * π * p.2) • (w + (p.1 * k) • v)) :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).smul
        (contDiff_const.add ((contDiff_fst.mul contDiff_const).smul contDiff_const))
    exact h1.add h2
  · ext s i; simp [ellipse]
  · ext s i; simp [ellipse]
  · intro t _
    have hli_t : LinIndep2 v (w + (t * k) • v) := by
      intro a b hab
      have h' : (a + b * (t * k)) • v + b • w = 0 := by
        ext i; have := congr_fun hab i; simp at this ⊢; linarith
      obtain ⟨h1, h2⟩ := hli _ _ h'
      exact ⟨by rw [h2, zero_mul, add_zero] at h1; exact h1, h2⟩
    refine ⟨isLoop_ellipse hli_t, ?_⟩
    rw [action_ellipse, action_ellipse, Ω_add_right, Ω_smul_right, Ω_self, mul_zero, add_zero]

lemma linIndep2_of_not_mem_span {v w u : V} (hli : LinIndep2 v w)
    (hnot : u ∉ Submodule.span ℝ ({v, w} : Set V)) : LinIndep2 v u := by
  intro a b hab
  by_cases hb : b = 0
  · subst hb; simp only [zero_smul, add_zero] at hab
    exact ⟨(hli a 0 (by simpa using hab)).1, rfl⟩
  · exfalso; apply hnot
    have hu : u = (-(a / b)) • v := by
      ext i; have := congr_fun hab i; simp at this ⊢
      have hl : b * u i = -(a * v i) := by linarith
      calc u i = b * u i / b := (mul_div_cancel_left₀ _ hb).symm
        _ = -(a * v i) / b := by rw [hl]
        _ = -(a / b * v i) := by ring
    rw [hu]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Every ellipse `(e₀, w)` with `Ω e₀ w = a` is isotopic to `modelLoop (π * a)`. -/
lemma isotopic_ellipse_e0 {w : V} (hli : LinIndep2 (Pi.single 0 (1 : ℝ)) w) :
    Isotopic (ellipse (Pi.single 0 1) w) (modelLoop (action (ellipse (Pi.single 0 1) w))) := by
  let e0 : V := Pi.single 0 1
  let e1 : V := Pi.single 1 1
  let e2 : V := Pi.single 2 1
  let e3 : V := Pi.single 3 1
  have hact : action (ellipse e0 w) = π * Ω e0 w := action_ellipse e0 w
  have hM_eq : modelLoop (action (ellipse e0 w)) = ellipse e0 (e1 + Ω e0 w • e2) := by
    unfold modelLoop
    rw [hact, mul_div_cancel_left₀ (Ω e0 w) Real.pi_ne_zero]
  rw [hM_eq]
  let M : V := e1 + Ω e0 w • e2
  have hΩM : Ω e0 M = Ω e0 w := by simp [e0, e1, e2, M, Ω, ω]
  by_cases hnot : M ∉ Submodule.span ℝ ({e0, w} : Set V)
  · exact isotopic_ellipse_move_right hli hΩM hnot
  · let z : V := e3 + Ω e0 w • e2
    have hΩz : Ω e0 z = Ω e0 w := by simp [e0, e2, e3, z, Ω, ω]
    have hnot_M : z ∉ Submodule.span ℝ ({e0, M} : Set V) := by
      intro hm
      rw [Submodule.mem_span_pair] at hm
      rcases hm with ⟨p, q, hpq⟩
      have h3 := congr_fun hpq 3
      simp [e0, e1, e2, e3, M, z] at h3
    have hnot_w : z ∉ Submodule.span ℝ ({e0, w} : Set V) := by
      intro hz
      have hM_in : M ∈ Submodule.span ℝ ({e0, w} : Set V) := not_not.mp hnot
      rw [Submodule.mem_span_pair] at hM_in hz
      rcases hM_in with ⟨p1, q1, hp1⟩
      rcases hz with ⟨p2, q2, hp2⟩
      have hq1 : q1 ≠ 0 := by
        intro h0; subst h0; simp only [zero_smul, add_zero] at hp1
        have h1 := congr_fun hp1 1; simp [e0, e1, e2, M] at h1
      apply hnot_M
      rw [Submodule.mem_span_pair]
      refine ⟨p2 - (q2 / q1) * p1, q2 / q1, ?_⟩
      ext i
      have h1 := congr_fun hp1 i
      have h2 := congr_fun hp2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      have hl : q1 * z i = (q1 * p2 - q2 * p1) * e0 i + q2 * M i := by
        rw [← h1, ← h2]; ring
      calc (p2 - q2 / q1 * p1) * e0 i + q2 / q1 * M i
          = ((q1 * p2 - q2 * p1) * e0 i + q2 * M i) / q1 := by field_simp [hq1]
        _ = q1 * z i / q1 := by rw [← hl]
        _ = z i := mul_div_cancel_left₀ _ hq1
    have h1 := isotopic_ellipse_move_right hli hΩz hnot_w
    have hli_z : LinIndep2 e0 z := linIndep2_of_not_mem_span hli hnot_w
    have hM_not_z : M ∉ Submodule.span ℝ ({e0, z} : Set V) := by
      intro hm
      rw [Submodule.mem_span_pair] at hm
      rcases hm with ⟨p, q, hpq⟩
      have h1 := congr_fun hpq 1
      simp [e0, e1, e2, e3, M, z] at h1
    exact h1.trans (isotopic_ellipse_move_right hli_z (hΩM.trans hΩz.symm) hM_not_z)

/-- Every embedded ellipse `ellipse v w` is action-preservingly isotopic to `modelLoop (action (ellipse v w))`. -/
lemma isotopic_ellipse_model {v w : V} (hli : LinIndep2 v w) :
    Isotopic (ellipse v w) (modelLoop (action (ellipse v w))) := by
  let e0 : V := Pi.single 0 1
  have he0_ne : e0 ≠ 0 := by intro h; have := congr_fun h 0; simp [e0] at this
  by_cases hv_e0 : v ∈ Submodule.span ℝ ({e0} : Set V)
  · rw [Submodule.mem_span_singleton] at hv_e0
    rcases hv_e0 with ⟨c, rfl⟩
    have hc : c ≠ 0 := by intro h0; subst h0; exact linIndep2_ne_left hli (by simp)
    by_cases hcp : 0 < c
    · have hsc := isotopic_ellipse_scale hli (inv_pos.mpr hcp)
      have h1 : c⁻¹ • (c • e0) = e0 := inv_smul_smul₀ hc e0
      rw [h1] at hsc
      have hli' : LinIndep2 e0 ((c⁻¹)⁻¹ • w) := by
        intro p q hpq
        have := hli (p * c⁻¹) (q * c) (by
          ext i; have hi := congr_fun hpq i; simp at hi ⊢
          have : p * c⁻¹ * (c * e0 i) = p * e0 i := by field_simp [hc]
          linarith)
        exact ⟨(mul_eq_zero.mp this.1).resolve_right (inv_ne_zero hc),
               (mul_eq_zero.mp this.2).resolve_right hc⟩
      have h2 := isotopic_ellipse_e0 hli'
      rw [← hsc.action_eq] at h2
      exact hsc.trans h2
    · have hcn : 0 < -c := by linarith [lt_of_le_of_ne (not_lt.mp hcp) hc]
      have hsh := isotopic_ellipse_shift_half hli
      have hli_neg : LinIndep2 (-(c • e0)) (-w) := by
        intro p q hpq
        have := hli (-p) (-q) (by ext i; have := congr_fun hpq i; simp at this ⊢; linarith)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      have hsc := isotopic_ellipse_scale hli_neg (inv_pos.mpr hcn)
      have h1 : (-c)⁻¹ • (-(c • e0)) = e0 := by
        rw [← neg_smul, inv_smul_smul₀ (neg_ne_zero.mpr hc)]
      rw [h1] at hsc
      have hli' : LinIndep2 e0 (((-c)⁻¹)⁻¹ • (-w)) := by
        intro p q hpq
        have := hli_neg (p * (-c)⁻¹) (q * (-c)) (by
          ext i; have hi := congr_fun hpq i; simp at hi ⊢
          have : p * c⁻¹ * (c * e0 i) = p * e0 i := by field_simp [hc]
          linarith)
        exact ⟨(mul_eq_zero.mp this.1).resolve_right (inv_ne_zero (neg_ne_zero.mpr hc)),
               (mul_eq_zero.mp this.2).resolve_right (neg_ne_zero.mpr hc)⟩
      have h2 := isotopic_ellipse_e0 hli'
      have hact := (hsh.trans hsc).action_eq
      rw [← hact] at h2
      exact (hsh.trans hsc).trans h2
  · by_cases ha : Ω v w = 0
    · by_cases hve : Ω v e0 = 0
      · by_cases he_in : e0 ∉ Submodule.span ℝ ({v, w} : Set V)
        · have h1 := isotopic_ellipse_move_right hli (by rw [hve, ha]) he_in
          have hli1 : LinIndep2 v e0 := linIndep2_of_not_mem_span hli he_in
          have h2 := isotopic_ellipse_shift_quarter hli1
          have hli2 : LinIndep2 e0 (-v) := by
            intro p q hpq
            have := hli1 (-q) p (by ext i; have := congr_fun hpq i; simp at this ⊢; linarith)
            exact ⟨this.2, by linarith [this.1]⟩
          have h3 := isotopic_ellipse_e0 hli2
          rw [← (h1.trans h2).action_eq] at h3
          exact (h1.trans h2).trans h3
        · have hz_ex : ∃ z : V, Ω v z = 0 ∧ z ∉ Submodule.span ℝ ({v, w} : Set V) := by
            by_contra h
            push Not at h
            have hle : LinearMap.ker (omegaLeft v) ≤ Submodule.span ℝ ({v, w} : Set V) := by
              intro z hz
              have h0 : Ω z v = 0 := hz
              exact h z (by rw [Ω_skew]; exact neg_eq_zero.mpr h0)
            have hrank1 := finrank_ker_omegaLeft (linIndep2_ne_left hli)
            have hrank2 := finrank_span_pair_le_two v w
            have hmono := Submodule.finrank_mono hle
            omega
          rcases hz_ex with ⟨z, hΩz, hz_not⟩
          have h1 := isotopic_ellipse_move_right hli (by rw [hΩz, ha]) hz_not
          have hli1 : LinIndep2 v z := linIndep2_of_not_mem_span hli hz_not
          have he0_not_vz : e0 ∉ Submodule.span ℝ ({v, z} : Set V) := by
            intro hm
            rw [Submodule.mem_span_pair] at hm
            rcases hm with ⟨p, q, hpq⟩
            by_cases hq : q = 0
            · subst hq; simp only [zero_smul, add_zero] at hpq
              apply hv_e0
              rw [Submodule.mem_span_singleton]
              have hp : p ≠ 0 := by intro h0; subst h0; simp at hpq; exact he0_ne hpq.symm
              refine ⟨p⁻¹, ?_⟩
              rw [← hpq, inv_smul_smul₀ hp]
            · apply hz_not
              have hz_eq : z = (-(p / q)) • v + q⁻¹ • e0 := by
                ext i; have hi := congr_fun hpq i; simp at hi ⊢
                have hl : q * z i = e0 i - p * v i := by linarith
                calc z i = q * z i / q := (mul_div_cancel_left₀ _ hq).symm
                  _ = (e0 i - p * v i) / q := by rw [hl]
                  _ = -(p / q * v i) + q⁻¹ * e0 i := by ring
              rw [hz_eq]
              exact Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ _ (not_not.mp he_in))
          have h2 := isotopic_ellipse_move_right hli1 (by rw [hve, hΩz]) he0_not_vz
          have hli2 : LinIndep2 v e0 := linIndep2_of_not_mem_span hli1 he0_not_vz
          have h3 := isotopic_ellipse_shift_quarter hli2
          have hli3 : LinIndep2 e0 (-v) := by
            intro p q hpq
            have := hli2 (-q) p (by ext i; have := congr_fun hpq i; simp at this ⊢; linarith)
            exact ⟨this.2, by linarith [this.1]⟩
          have h4 := isotopic_ellipse_e0 hli3
          rw [← ((h1.trans h2).trans h3).action_eq] at h4
          exact ((h1.trans h2).trans h3).trans h4
      · let W : Submodule ℝ V := LinearMap.ker (omegaLeft v) ⊓ LinearMap.ker (omegaLeft e0)
        have hW_rank : 2 ≤ Module.finrank ℝ W := by
          let U : Submodule ℝ V := LinearMap.ker (omegaLeft v) ⊔ LinearMap.ker (omegaLeft e0)
          have h1 : Module.finrank ℝ U + Module.finrank ℝ W =
              Module.finrank ℝ (LinearMap.ker (omegaLeft v)) + Module.finrank ℝ (LinearMap.ker (omegaLeft e0)) :=
            Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (omegaLeft v)) (LinearMap.ker (omegaLeft e0))
          have hle4 : Module.finrank ℝ U ≤ 4 := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le U
          have hkv := finrank_ker_omegaLeft (linIndep2_ne_left hli)
          have hke := finrank_ker_omegaLeft he0_ne
          omega
        have hz_ex : ∃ z : V, Ω v z = 0 ∧ Ω e0 z = 0 ∧ z ∉ Submodule.span ℝ ({v, w} : Set V) := by
          by_contra h
          push Not at h
          have hW_sub : W ≤ Submodule.span ℝ ({v, w} : Set V) := by
            intro z hz
            have h1 : Ω z v = 0 := hz.1
            have h2 : Ω z e0 = 0 := hz.2
            exact h z (by rw [Ω_skew]; exact neg_eq_zero.mpr h1) (by rw [Ω_skew]; exact neg_eq_zero.mpr h2)
          have hrank2 := finrank_span_pair_le_two v w
          have heq_sub : W = Submodule.span ℝ ({v, w} : Set V) :=
            Submodule.eq_of_le_of_finrank_le hW_sub (by omega)
          have hv_in : v ∈ W := heq_sub ▸ Submodule.subset_span (by simp)
          have h0 : Ω v e0 = 0 := hv_in.2
          exact hve h0
        rcases hz_ex with ⟨z, hΩvz, hΩez, hz_not⟩
        have h1 := isotopic_ellipse_move_right hli (by rw [hΩvz, ha]) hz_not
        have hli1 : LinIndep2 v z := linIndep2_of_not_mem_span hli hz_not
        have he0_not_vz : e0 ∉ Submodule.span ℝ ({v, z} : Set V) := by
          intro hm
          rw [Submodule.mem_span_pair] at hm
          rcases hm with ⟨p, q, hpq⟩
          have := congr_arg (Ω v) hpq
          rw [Ω_add_right, Ω_smul_right, Ω_smul_right, Ω_self, hΩvz, mul_zero, mul_zero, add_zero] at this
          exact hve this.symm
        have h2 := isotopic_ellipse_move_left hli1 (by rw [hΩez, hΩvz]) he0_not_vz
        have hli2 : LinIndep2 e0 z := by
          intro p q hpq
          by_cases hp : p = 0
          · subst hp; simp only [zero_smul, zero_add] at hpq
            exact ⟨rfl, (smul_eq_zero.mp hpq).resolve_right (linIndep2_ne_right hli1)⟩
          · exfalso; apply he0_not_vz
            have : e0 = (-(q / p)) • z := by
              ext i; have hi := congr_fun hpq i; simp at hi ⊢
              have hl : p * e0 i = -(q * z i) := by linarith
              calc e0 i = p * e0 i / p := (mul_div_cancel_left₀ _ hp).symm
                _ = -(q * z i) / p := by rw [hl]
                _ = -(q / p * z i) := by ring
            rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        have h3 := isotopic_ellipse_e0 hli2
        rw [← (h1.trans h2).action_eq] at h3
        exact (h1.trans h2).trans h3
    · let a := Ω v w
      let M : V := Pi.single 1 1 + a • Pi.single 2 1
      let Z : Set V :=
        (Submodule.span ℝ ({v, w} : Set V) : Set V) ∪
        (Submodule.span ℝ ({e0, M} : Set V) : Set V) ∪
        (Submodule.span ℝ ({v, e0} : Set V) : Set V) ∪
        {u : V | Ω u v = 0} ∪
        {u : V | Ω u e0 = 0}
      have hZ : volume Z = 0 := by
        refine measure_union_null (measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_) ?_
        · exact volume_span_pair_zero v w
        · exact volume_span_pair_zero e0 M
        · exact volume_span_pair_zero v e0
        · exact volume_ker_omegaLeft_zero (linIndep2_ne_left hli)
        · exact volume_ker_omegaLeft_zero he0_ne
      obtain ⟨z, hz⟩ := exists_avoiding hZ
      simp only [Z, Set.mem_union, Set.mem_ofPred_eq, not_or] at hz
      rcases hz with ⟨⟨⟨⟨hz_vw, hz_eM⟩, hz_ve⟩, hz_Ωv⟩, hz_Ωe⟩
      have hΩvz : Ω v z ≠ 0 := by rw [Ω_skew]; exact neg_ne_zero.mpr hz_Ωv
      have hΩez : Ω e0 z ≠ 0 := by rw [Ω_skew]; exact neg_ne_zero.mpr hz_Ωe
      have hpos_case : ∀ (v' w' : V), LinIndep2 v' w' → Ω v' w' = a →
          v' ∉ Submodule.span ℝ ({e0} : Set V) →
          z ∉ Submodule.span ℝ ({v', w'} : Set V) →
          z ∉ Submodule.span ℝ ({v', e0} : Set V) →
          Ω v' z ≠ 0 → 0 < Ω v' z / Ω e0 z →
          Isotopic (ellipse v' w') (modelLoop (action (ellipse v' w'))) := by
        intro v' w' hli' ha' hv'_e0 hz_vw' hz_ve' hΩvz' hpos
        let r1 : ℝ := a / Ω v' z
        have hr1 : r1 ≠ 0 := div_ne_zero ha hΩvz'
        let w1 : V := r1 • z
        have hΩw1 : Ω v' w1 = Ω v' w' := by
          rw [Ω_smul_right, show r1 * Ω v' z = a from div_mul_cancel₀ a hΩvz', ha']
        have hw1_not : w1 ∉ Submodule.span ℝ ({v', w'} : Set V) := by
          intro hm; apply hz_vw'
          simpa [w1, inv_smul_smul₀ hr1] using Submodule.smul_mem _ r1⁻¹ hm
        have step1 := isotopic_ellipse_move_right hli' hΩw1 hw1_not
        have hli1 : LinIndep2 v' w1 := linIndep2_of_not_mem_span hli' hw1_not
        let r2 : ℝ := Ω v' z / Ω e0 z
        have hr2_pos : 0 < r2 := hpos
        let v1 : V := r2 • e0
        have hΩv1 : Ω v1 w1 = Ω v' w1 := by
          rw [Ω_smul_left, Ω_smul_right, hΩw1, ha']
          dsimp only [r1, r2]; field_simp [hΩvz', hΩez]
        have hv1_not : v1 ∉ Submodule.span ℝ ({v', w1} : Set V) := by
          intro hm
          rw [Submodule.mem_span_pair] at hm
          rcases hm with ⟨p, q, hpq⟩
          by_cases hq : q = 0
          · subst hq; simp only [zero_smul, add_zero] at hpq
            apply hv'_e0
            rw [Submodule.mem_span_singleton]
            have hp : p ≠ 0 := by
              intro h0; subst h0; simp [v1] at hpq
              exact hr2_pos.ne' ((smul_eq_zero.mp hpq.symm).resolve_right he0_ne)
            refine ⟨r2 / p, ?_⟩
            ext i; have hi := congr_fun hpq i; simp [v1] at hi ⊢
            have hl : p * v' i = r2 * e0 i := by linarith
            calc r2 / p * e0 i = r2 * e0 i / p := by ring
              _ = p * v' i / p := by rw [← hl]
              _ = v' i := mul_div_cancel_left₀ _ hp
          · apply hz_ve'
            have hqr1 : q * r1 ≠ 0 := mul_ne_zero hq hr1
            have hz_eq : z = (-(p / (q * r1))) • v' + (r2 / (q * r1)) • e0 := by
              ext i; have hi := congr_fun hpq i; simp [v1, w1] at hi ⊢
              have hl : (q * r1) * z i = r2 * e0 i - p * v' i := by linarith
              calc z i = (q * r1) * z i / (q * r1) := (mul_div_cancel_left₀ _ hqr1).symm
                _ = (r2 * e0 i - p * v' i) / (q * r1) := by rw [hl]
                _ = -(p / (q * r1) * v' i) + r2 / (q * r1) * e0 i := by ring
            rw [hz_eq]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        have step2 := isotopic_ellipse_move_left hli1 hΩv1 hv1_not
        have hli2 : LinIndep2 v1 w1 := by
          intro p q hpq
          by_cases hp : p = 0
          · subst hp; simp only [zero_smul, zero_add] at hpq
            exact ⟨rfl, (smul_eq_zero.mp hpq).resolve_right (linIndep2_ne_right hli1)⟩
          · exfalso; apply hv1_not
            have : v1 = (-(q / p)) • w1 := by
              ext i; have hi := congr_fun hpq i; simp at hi ⊢
              have hl : p * v1 i = -(q * w1 i) := by linarith
              calc v1 i = p * v1 i / p := (mul_div_cancel_left₀ _ hp).symm
                _ = -(q * w1 i) / p := by rw [hl]
                _ = -(q / p * w1 i) := by ring
            rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        have step3 := isotopic_ellipse_scale hli2 (inv_pos.mpr hr2_pos)
        have hv1_eq : r2⁻¹ • v1 = e0 := inv_smul_smul₀ hr2_pos.ne' e0
        rw [hv1_eq] at step3
        have hli3 : LinIndep2 e0 ((r2⁻¹)⁻¹ • w1) := by
          intro p q hpq
          have := hli2 (p * r2⁻¹) (q * r2) (by
            ext i; have hi := congr_fun hpq i; simp [v1] at hi ⊢
            have : p * r2⁻¹ * (r2 * e0 i) = p * e0 i := by field_simp [hr2_pos.ne']
            linarith)
          exact ⟨(mul_eq_zero.mp this.1).resolve_right (inv_ne_zero hr2_pos.ne'),
                 (mul_eq_zero.mp this.2).resolve_right hr2_pos.ne'⟩
        have step4 := isotopic_ellipse_e0 hli3
        rw [← ((step1.trans step2).trans step3).action_eq] at step4
        exact ((step1.trans step2).trans step3).trans step4
      rcases lt_or_gt_of_ne (div_ne_zero hΩvz hΩez) with hneg | hpos
      · have hsh := isotopic_ellipse_shift_half hli
        have hli_neg : LinIndep2 (-v) (-w) := by
          intro p q hpq
          have := hli (-p) (-q) (by ext i; have := congr_fun hpq i; simp at this ⊢; linarith)
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        have hv_neg_e0 : -v ∉ Submodule.span ℝ ({e0} : Set V) := by
          intro hm; apply hv_e0; simpa using Submodule.neg_mem _ hm
        have hneg_span_vw : z ∉ Submodule.span ℝ ({-v, -w} : Set V) := by
          intro hm; apply hz_vw
          have hsub : Submodule.span ℝ ({-v, -w} : Set V) ≤ Submodule.span ℝ ({v, w} : Set V) := by
            rw [Submodule.span_le]; intro x hx; rcases hx with rfl | rfl
            · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
            · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
          exact hsub hm
        have hneg_span_ve : z ∉ Submodule.span ℝ ({-v, e0} : Set V) := by
          intro hm; apply hz_ve
          have hsub : Submodule.span ℝ ({-v, e0} : Set V) ≤ Submodule.span ℝ ({v, e0} : Set V) := by
            rw [Submodule.span_le]; intro x hx; rcases hx with rfl | rfl
            · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
            · exact Submodule.subset_span (by simp)
          exact hsub hm
        have hΩ_neg : Ω (-v) (-w) = a := by rw [Ω_neg_left, Ω_neg_right, neg_neg]
        have hΩvz_neg : Ω (-v) z ≠ 0 := by rw [Ω_neg_left]; exact neg_ne_zero.mpr hΩvz
        have hpos_neg : 0 < Ω (-v) z / Ω e0 z := by rw [Ω_neg_left, neg_div]; linarith
        have hres := hpos_case (-v) (-w) hli_neg hΩ_neg hv_neg_e0 hneg_span_vw hneg_span_ve hΩvz_neg hpos_neg
        rw [← hsh.action_eq] at hres
        exact hsh.trans hres
      · exact hpos_case v w hli rfl hv_e0 hz_vw hz_ve hΩvz hpos

/-! ### Section 6a: Unconstrained smooth isotopy in `ℝ⁴` -/

/-- Smooth isotopy through embedded loops (without action constraint). -/
def SmoothIsotopic (γ₁ γ₂ : ℝ → V) : Prop :=
  ∃ Γ : ℝ → ℝ → V, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ p.1 p.2) ∧
    Γ 0 = γ₁ ∧ Γ 1 = γ₂ ∧ ∀ t ∈ Icc (0 : ℝ) 1, IsLoop (Γ t)

lemma SmoothIsotopic.of_isotopic {γ₁ γ₂ : ℝ → V} (h : Isotopic γ₁ γ₂) : SmoothIsotopic γ₁ γ₂ := by
  rcases h with ⟨Γ, hcd, h0, h1, hp⟩
  exact ⟨Γ, hcd, h0, h1, fun t ht => (hp t ht).1⟩

lemma SmoothIsotopic.symm {γ₁ γ₂ : ℝ → V} (h : SmoothIsotopic γ₁ γ₂) : SmoothIsotopic γ₂ γ₁ := by
  rcases h with ⟨Γ, hΓ, h0, h1, hp⟩
  refine ⟨fun t s => Γ (1 - t) s, ?_, by simp [h1], by simp [h0], ?_⟩
  · exact hΓ.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  · intro t ht
    exact hp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma SmoothIsotopic.trans {γ₁ γ₂ γ₃ : ℝ → V}
    (h₁₂ : SmoothIsotopic γ₁ γ₂) (h₂₃ : SmoothIsotopic γ₂ γ₃) : SmoothIsotopic γ₁ γ₃ := by
  rcases h₁₂ with ⟨Γ₁, hΓ₁, h10, h11, hp1⟩
  rcases h₂₃ with ⟨Γ₂, hΓ₂, h20, h21, hp2⟩
  let Γ : ℝ → ℝ → V := fun t s =>
    if t ≤ 1 / 2 then Γ₁ (smoothStep (2 * t)) s else Γ₂ (smoothStep (2 * t - 1)) s
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ⟨t, s⟩
    by_cases ht : t < 1 / 2
    · have hU : IsOpen {p : ℝ × ℝ | p.1 < 1 / 2} := isOpen_lt continuous_fst continuous_const
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ₁ (smoothStep (2 * p.1)) p.2) (t, s) :=
        (hΓ₁.comp ((smoothStep_contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).contDiffAt
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds ht] with p hp
      simp only [Γ, if_pos hp.le]
    · by_cases ht2 : 1 / 2 < t
      · have hU : IsOpen {p : ℝ × ℝ | 1 / 2 < p.1} := isOpen_lt continuous_const continuous_fst
        have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ₂ (smoothStep (2 * p.1 - 1)) p.2) (t, s) :=
          (hΓ₂.comp ((smoothStep_contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd)).contDiffAt
        refine hcd.congr_of_eventuallyEq ?_
        filter_upwards [hU.mem_nhds ht2] with p hp
        simp only [Γ, if_neg (not_le.mpr hp)]
      · have ht_eq : t = 1 / 2 := le_antisymm (not_lt.mp ht2) (not_lt.mp ht)
        have hU : IsOpen {p : ℝ × ℝ | 3 / 8 < p.1 ∧ p.1 < 5 / 8} :=
          (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
        have hmem : (t, s) ∈ {p : ℝ × ℝ | 3 / 8 < p.1 ∧ p.1 < 5 / 8} := by
          simp [ht_eq]; norm_num
        have hγ2_cd : ContDiff ℝ (⊤ : ℕ∞) γ₂ := (hp2 0 ⟨le_rfl, zero_le_one⟩).1 |> fun h => h20 ▸ h
        refine (hγ2_cd.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [hU.mem_nhds hmem] with p hp
        change Γ p.1 p.2 = γ₂ p.2
        simp only [Γ]
        split_ifs with hle
        · rw [smoothStep_one_of_ge (by linarith [hp.1]), h11]
        · rw [smoothStep_zero_of_le (by linarith [hp.2]), h20]
  · ext s i
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hs0 : smoothStep (2 * (0 : ℝ)) = 0 := smoothStep_zero_of_le (by norm_num)
    simp only [Γ, if_pos h0, hs0, h10]
  · ext s i
    have hnot : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    have hs1 : smoothStep (2 * (1 : ℝ) - 1) = 1 := smoothStep_one_of_ge (by norm_num)
    simp only [Γ, if_neg hnot, hs1, h21]
  · intro t _
    simp only [Γ]
    split_ifs with hle
    · exact hp1 _ (smoothStep_mem_Icc _)
    · exact hp2 _ (smoothStep_mem_Icc _)

lemma smoothIsotopic_add_smul {γ : ℝ → V} (hγ : IsLoop γ) {u : V}
    (hsec : u ∉ Set.range (secantMap γ)) (htan : u ∉ Set.range (tangentMap γ))
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfp : ∀ s, f (s + 1) = f s) :
    SmoothIsotopic γ (fun s => γ s + f s • u) := by
  refine ⟨fun t s => γ s + (t * f s) • u, ?_, ?_, ?_, ?_⟩
  · exact (hγ.1.comp contDiff_snd).add ((contDiff_fst.mul (hf.comp contDiff_snd)).smul contDiff_const)
  · ext s; simp
  · ext s; simp
  · intro t _
    refine ⟨hγ.1.add ((contDiff_const.mul hf).smul contDiff_const), ?_, ?_, ?_⟩
    · intro s; dsimp only; rw [hγ.2.1 s, hfp s]
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      by_contra hne
      have hγne : γ s₁ - γ s₂ ≠ 0 := sub_ne_zero.mpr (fun h => hne (hγ.2.2.1 s₁ hs₁ s₂ hs₂ h))
      have hdiff : γ s₁ - γ s₂ = (t * f s₂ - t * f s₁) • u := by
        ext i; have := congr_fun heq i; simp at this ⊢; linarith
      have hc : t * f s₂ - t * f s₁ ≠ 0 := by
        intro hc; rw [hc, zero_smul] at hdiff; exact hγne hdiff
      apply hsec
      refine ⟨![s₁, s₂, (t * f s₂ - t * f s₁)⁻¹, 0], ?_⟩
      simp only [secantMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hdiff, inv_smul_smul₀ hc]
    · intro s h0
      have hγd := hγ.1.differentiable (by simp)
      have hfd := hf.differentiable (by simp)
      have hd : deriv (fun u_1 => γ u_1 + (t * f u_1) • u) s = deriv γ s + (t * deriv f s) • u :=
        ((hγd s).hasDerivAt.fun_add (((hfd s).hasDerivAt.const_mul t).smul_const u)).deriv
      rw [hd] at h0
      have hc : -(t * deriv f s) ≠ 0 := by
        intro hc
        have h0' : t * deriv f s = 0 := by linarith
        rw [h0', zero_smul, add_zero] at h0
        exact hγ.2.2.2 s h0
      have hvec : deriv γ s = (-(t * deriv f s)) • u := by
        ext i; have := congr_fun h0 i; simp at this ⊢; linarith
      apply htan
      refine ⟨![s, (-(t * deriv f s))⁻¹, 0, 0], ?_⟩
      simp only [tangentMap, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hvec, inv_smul_smul₀ hc]

/-- Euclidean dot product on `ℝ⁴`. -/
def dot (u v : V) : ℝ := ∑ i : Fin 4, u i * v i

lemma dot_comm (u v : V) : dot u v = dot v u := by
  simp only [dot, mul_comm]

lemma dot_add_right (u v w : V) : dot u (v + w) = dot u v + dot u w := by
  simp [dot, Fin.sum_univ_four]; ring

lemma dot_smul_right (c : ℝ) (u v : V) : dot u (c • v) = c * dot u v := by
  simp [dot, Fin.sum_univ_four]; ring

lemma dot_self_nonneg (u : V) : 0 ≤ dot u u := by
  unfold dot
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

lemma dot_self_pos {u : V} (hu : u ≠ 0) : 0 < dot u u := by
  have hnn := dot_self_nonneg u
  refine lt_of_le_of_ne hnn ?_
  intro h0
  apply hu
  ext i
  have hi : u i * u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp h0.symm i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

lemma abs_dot_le_norm (u v : V) : |dot u v| ≤ 4 * ‖u‖ * ‖v‖ := by
  calc |dot u v|
      = |∑ i : Fin 4, u i * v i| := rfl
    _ ≤ ∑ i : Fin 4, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
    _ = 4 * ‖u‖ * ‖v‖ := by simp [Finset.sum_const, mul_assoc]

lemma exists_orth_unit {u : V} (hu : u ≠ 0) : ∃ w₀ : V, dot u w₀ = 0 ∧ dot w₀ w₀ = 1 := by
  have hJu : J u ≠ 0 := by
    intro h0; apply hu
    have := congr_arg J h0
    rw [J_J, show J 0 = 0 by ext i; fin_cases i <;> simp [J]] at this
    exact neg_eq_zero.mp this
  have hrank := finrank_ker_omegaLeft hJu
  have hne_bot : LinearMap.ker (omegaLeft (J u)) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hrank; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hdot0 : dot u w = 0 := by
    have h0 : Ω w (J u) = 0 := hw_mem
    have h1 : Ω (J u) w = 0 := by rw [Ω_skew]; exact neg_eq_zero.mpr h0
    rw [Ω_eq_dot_J, J_J] at h1
    have h2 : ∑ i : Fin 4, (-u) i * w i = -dot u w := by
      simp [dot, Fin.sum_univ_four]
    linarith
  have hpos := dot_self_pos hw_ne
  let r := Real.sqrt (dot w w)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  refine ⟨r⁻¹ • w, ?_, ?_⟩
  · rw [dot_smul_right, hdot0, mul_zero]
  · rw [dot_smul_right, dot_comm, dot_smul_right, dot_comm]
    have hsq : r * r = dot w w := Real.mul_self_sqrt hpos.le
    calc r⁻¹ * (r⁻¹ * dot w w) = r⁻¹ * (r⁻¹ * (r * r)) := by rw [hsq]
      _ = 1 := by field_simp [hr.ne']

/-- Projection-based embeddedness: if `P₁(γ s) = e₁ s` and `P₂(γ s) = e₂ s` have derivatives
bounded by `R₁/2` and `R₂/2`, then `(1-t) γ + R₁ cos u₁ + R₂ sin u₂` is embedded for all `t ∈ [0,1]`. -/
lemma isLoop_of_proj_bound {γ : ℝ → V} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγp : ∀ s, γ (s + 1) = γ s)
    {u₁ u₂ : V} (P₁ P₂ : V →ₗ[ℝ] ℝ)
    (hP₁₁ : P₁ u₁ = 1) (hP₁₂ : P₁ u₂ = 0) (hP₂₁ : P₂ u₁ = 0) (hP₂₂ : P₂ u₂ = 1)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hb₁ : ∀ s, |deriv (fun x => P₁ (γ x)) s| ≤ R₁ / 2)
    (hb₂ : ∀ s, |deriv (fun x => P₂ (γ x)) s| ≤ R₂ / 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLoop (fun s => (1 - t) • γ s + (R₁ * Real.cos (2 * π * s)) • u₁ + (R₂ * Real.sin (2 * π * s)) • u₂) := by
  let η : ℝ → V := fun s => (1 - t) • γ s + (R₁ * Real.cos (2 * π * s)) • u₁ + (R₂ * Real.sin (2 * π * s)) • u₂
  let e₁ : ℝ → ℝ := fun s => P₁ (γ s)
  let e₂ : ℝ → ℝ := fun s => P₂ (γ s)
  have hP₁_cd : ContDiff ℝ (⊤ : ℕ∞) P₁ := P₁.toContinuousLinearMap.contDiff
  have hP₂_cd : ContDiff ℝ (⊤ : ℕ∞) P₂ := P₂.toContinuousLinearMap.contDiff
  have he₁_cd : ContDiff ℝ (⊤ : ℕ∞) e₁ := hP₁_cd.comp hγ
  have he₂_cd : ContDiff ℝ (⊤ : ℕ∞) e₂ := hP₂_cd.comp hγ
  have he₁_p : ∀ s, e₁ (s + 1) = e₁ s := fun s => by simp [e₁, hγp s]
  have he₂_p : ∀ s, e₂ (s + 1) = e₂ s := fun s => by simp [e₂, hγp s]
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := by
    dsimp only [η]
    exact (((contDiff_const (c := (1 - t : ℝ))).smul hγ).add
      (((contDiff_const (c := R₁)).mul (Real.contDiff_cos.comp ((contDiff_const (c := 2 * π)).mul contDiff_id))).smul (contDiff_const (c := u₁)))).add
      (((contDiff_const (c := R₂)).mul (Real.contDiff_sin.comp ((contDiff_const (c := 2 * π)).mul contDiff_id))).smul (contDiff_const (c := u₂)))
  have hP₁η : ∀ s, P₁ (η s) = (1 - t) * e₁ s + R₁ * Real.cos (2 * π * s) := by
    intro s; simp [η, e₁, map_add, map_smul, hP₁₁, hP₁₂]
  have hP₂η : ∀ s, P₂ (η s) = (1 - t) * e₂ s + R₂ * Real.sin (2 * π * s) := by
    intro s; simp [η, e₂, map_add, map_smul, hP₂₁, hP₂₂]
  have h1t_nn : 0 ≤ 1 - t := by linarith [ht.2]
  have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
  refine ⟨hη_cd, ?_, ?_, ?_⟩
  · intro s
    simp only [hγp s, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro s₁ hs₁ s₂ hs₂ heq
    by_contra hne
    have hmvt : ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → (∀ s, f (s + 1) = f s) →
        ∀ (M : ℝ), (∀ s, |deriv f s| ≤ M) →
        ∀ a b : ℝ, a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 → a < b →
        |f b - f a| ≤ M * min (b - a) (1 - (b - a)) := by
      intro f hf hfp M hM a b ha hb hab
      by_cases hhalf : b - a ≤ 1 / 2
      · rw [min_eq_left (by linarith)]
        have hcont : ContinuousOn f (Icc a b) := hf.continuous.continuousOn
        have hdiff : DifferentiableOn ℝ f (Ioo a b) := (hf.differentiable (by simp)).differentiableOn
        obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope f hab hcont hdiff
        have hsub : f b - f a = deriv f ξ * (b - a) := by
          rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
        rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hab)]
        exact mul_le_mul_of_nonneg_right (hM ξ) (sub_nonneg.mpr hab.le)
      · rw [min_eq_right (by linarith)]
        have hab' : b < a + 1 := by linarith [ha.1, hb.2]
        have hcont : ContinuousOn f (Icc b (a + 1)) := hf.continuous.continuousOn
        have hdiff : DifferentiableOn ℝ f (Ioo b (a + 1)) := (hf.differentiable (by simp)).differentiableOn
        obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope f hab' hcont hdiff
        have hsub : f (a + 1) - f b = deriv f ξ * (a + 1 - b) := by
          rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hab'.ne')]
        rw [hfp a] at hsub
        have hsub2 : f b - f a = -(deriv f ξ * (1 - (b - a))) := by linarith
        have hpos1 : 0 < 1 - (b - a) := by linarith [hab']
        rw [hsub2, abs_neg, abs_mul, abs_of_pos hpos1]
        exact mul_le_mul_of_nonneg_right (hM ξ) hpos1.le
    have hlt_case : ∀ a b : ℝ, a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 → a < b → η a = η b → False := by
      intro a b ha hb hab heq'
      let d := min (b - a) (1 - (b - a))
      have hd_pos : 0 < d := lt_min (sub_pos.mpr hab) (by linarith [ha.1, hb.2])
      have hd_le : d ≤ 1 / 2 := by
        by_cases h : b - a ≤ 1 / 2
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith)
      have h1 := congr_arg P₁ heq'
      have h2 := congr_arg P₂ heq'
      rw [hP₁η a, hP₁η b] at h1
      rw [hP₂η a, hP₂η b] at h2
      have hc_eq : R₁ * (Real.cos (2 * π * b) - Real.cos (2 * π * a)) = -((1 - t) * (e₁ b - e₁ a)) := by linarith
      have hs_eq : R₂ * (Real.sin (2 * π * b) - Real.sin (2 * π * a)) = -((1 - t) * (e₂ b - e₂ a)) := by linarith
      have hbe₁ := hmvt e₁ he₁_cd he₁_p (R₁ / 2) hb₁ a b ha hb hab
      have hbe₂ := hmvt e₂ he₂_cd he₂_p (R₂ / 2) hb₂ a b ha hb hab
      have hc_bd : |Real.cos (2 * π * b) - Real.cos (2 * π * a)| ≤ d / 2 := by
        have hmul : R₁ * |Real.cos (2 * π * b) - Real.cos (2 * π * a)| ≤ R₁ * (d / 2) := by
          calc R₁ * |Real.cos (2 * π * b) - Real.cos (2 * π * a)|
              = |R₁ * (Real.cos (2 * π * b) - Real.cos (2 * π * a))| := by rw [abs_mul, abs_of_pos hR₁]
            _ = (1 - t) * |e₁ b - e₁ a| := by rw [hc_eq, abs_neg, abs_mul, abs_of_nonneg h1t_nn]
            _ ≤ 1 * (R₁ / 2 * d) := mul_le_mul h1t_le hbe₁ (abs_nonneg _) zero_le_one
            _ = R₁ * (d / 2) := by ring
        exact le_of_mul_le_mul_left hmul hR₁
      have hs_bd : |Real.sin (2 * π * b) - Real.sin (2 * π * a)| ≤ d / 2 := by
        have hmul : R₂ * |Real.sin (2 * π * b) - Real.sin (2 * π * a)| ≤ R₂ * (d / 2) := by
          calc R₂ * |Real.sin (2 * π * b) - Real.sin (2 * π * a)|
              = |R₂ * (Real.sin (2 * π * b) - Real.sin (2 * π * a))| := by rw [abs_mul, abs_of_pos hR₂]
            _ = (1 - t) * |e₂ b - e₂ a| := by rw [hs_eq, abs_neg, abs_mul, abs_of_nonneg h1t_nn]
            _ ≤ 1 * (R₂ / 2 * d) := mul_le_mul h1t_le hbe₂ (abs_nonneg _) zero_le_one
            _ = R₂ * (d / 2) := by ring
        exact le_of_mul_le_mul_left hmul hR₂
      have hsq_id : (Real.cos (2 * π * b) - Real.cos (2 * π * a)) ^ 2 +
          (Real.sin (2 * π * b) - Real.sin (2 * π * a)) ^ 2 = 4 * Real.sin (π * (b - a)) ^ 2 := by
        have hcos_sub := Real.cos_sub (2 * π * b) (2 * π * a)
        have h2m : Real.cos (2 * π * b - 2 * π * a) = 1 - 2 * Real.sin (π * (b - a)) ^ 2 := by
          rw [show 2 * π * b - 2 * π * a = 2 * (π * (b - a)) by ring, Real.cos_two_mul']
          have hsc := Real.sin_sq_add_cos_sq (π * (b - a))
          linarith
        have h1s := Real.sin_sq_add_cos_sq (2 * π * b)
        have h2s := Real.sin_sq_add_cos_sq (2 * π * a)
        linear_combination h1s + h2s + 2 * hcos_sub - 2 * h2m
      have hsin_d : Real.sin (π * (b - a)) = Real.sin (π * d) := by
        by_cases h : b - a ≤ 1 - (b - a)
        · simp [d, min_eq_left h]
        · simp only [d, min_eq_right (le_of_not_ge h)]
          rw [show π * (1 - (b - a)) = π - π * (b - a) by ring, Real.sin_pi_sub]
      have hsin_lb : 2 * d ≤ Real.sin (π * d) := by
        have hmul := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hd_pos.le)
          (by
            calc π * d ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left hd_le Real.pi_pos.le
              _ = π / 2 := by ring)
        have : 2 / π * (π * d) = 2 * d := by field_simp [Real.pi_ne_zero]
        linarith
      have hsq1 : (Real.cos (2 * π * b) - Real.cos (2 * π * a)) ^ 2 ≤ (d / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hc_bd 2
      have hsq2 : (Real.sin (2 * π * b) - Real.sin (2 * π * a)) ^ 2 ≤ (d / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hs_bd 2
      have hsin_sq : (2 * d) ^ 2 ≤ Real.sin (π * d) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hsin_lb 2
      have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos
      have h16 : 4 * (2 * d) ^ 2 ≤ (d / 2) ^ 2 + (d / 2) ^ 2 := by
        calc 4 * (2 * d) ^ 2 ≤ 4 * Real.sin (π * d) ^ 2 := by linarith
          _ = 4 * Real.sin (π * (b - a)) ^ 2 := by rw [hsin_d]
          _ = (Real.cos (2 * π * b) - Real.cos (2 * π * a)) ^ 2 +
              (Real.sin (2 * π * b) - Real.sin (2 * π * a)) ^ 2 := hsq_id.symm
          _ ≤ (d / 2) ^ 2 + (d / 2) ^ 2 := add_le_add hsq1 hsq2
      linarith [show 4 * (2 * d) ^ 2 = 16 * d ^ 2 by ring,
                show (d / 2) ^ 2 + (d / 2) ^ 2 = d ^ 2 / 2 by ring]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_case s₁ s₂ hs₁ hs₂ hlt heq
    · exact hlt_case s₂ s₁ hs₂ hs₁ hgt heq.symm
  · intro s h0
    have hηd := hη_cd.differentiable (by simp)
    have hd1 : deriv (fun x => P₁ (η x)) s = 0 := by
      have hc : HasDerivAt (fun x => P₁ (η x)) (P₁ (deriv η s)) s :=
        (P₁.toContinuousLinearMap.hasFDerivAt (x := η s)).comp_hasDerivAt s (hηd s).hasDerivAt
      rw [hc.deriv, h0, map_zero]
    have hd2 : deriv (fun x => P₂ (η x)) s = 0 := by
      have hc : HasDerivAt (fun x => P₂ (η x)) (P₂ (deriv η s)) s :=
        (P₂.toContinuousLinearMap.hasFDerivAt (x := η s)).comp_hasDerivAt s (hηd s).hasDerivAt
      rw [hc.deriv, h0, map_zero]
    have hlin : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * π)
    have hder1 : HasDerivAt (fun x => P₁ (η x))
        ((1 - t) * deriv e₁ s + R₁ * (-Real.sin (2 * π * s) * (2 * π))) s := by
      have hfun : (fun x => P₁ (η x)) = fun x => (1 - t) * e₁ x + R₁ * Real.cos (2 * π * x) :=
        funext hP₁η
      rw [hfun]
      exact ((he₁_cd.differentiable (by simp) s).hasDerivAt.const_mul (1 - t)).fun_add
        (((Real.hasDerivAt_cos (2 * π * s)).comp s hlin).const_mul R₁)
    have hder2 : HasDerivAt (fun x => P₂ (η x))
        ((1 - t) * deriv e₂ s + R₂ * (Real.cos (2 * π * s) * (2 * π))) s := by
      have hfun : (fun x => P₂ (η x)) = fun x => (1 - t) * e₂ x + R₂ * Real.sin (2 * π * x) :=
        funext hP₂η
      rw [hfun]
      exact ((he₂_cd.differentiable (by simp) s).hasDerivAt.const_mul (1 - t)).fun_add
        (((Real.hasDerivAt_sin (2 * π * s)).comp s hlin).const_mul R₂)
    rw [hder1.deriv] at hd1
    rw [hder2.deriv] at hd2
    have hsin_bd : 2 * π * |Real.sin (2 * π * s)| ≤ 1 / 2 := by
      have hmul : R₁ * (2 * π * |Real.sin (2 * π * s)|) ≤ R₁ * (1 / 2) := by
        have heq1 : R₁ * (2 * π * Real.sin (2 * π * s)) = (1 - t) * deriv e₁ s := by linarith
        have hpos2 : 0 < R₁ * (2 * π) := mul_pos hR₁ (mul_pos two_pos Real.pi_pos)
        calc R₁ * (2 * π * |Real.sin (2 * π * s)|)
            = |R₁ * (2 * π * Real.sin (2 * π * s))| := by
                rw [← mul_assoc, ← abs_of_pos hpos2, ← abs_mul, mul_assoc]
          _ = |(1 - t) * deriv e₁ s| := by rw [heq1]
          _ = (1 - t) * |deriv e₁ s| := by rw [abs_mul, abs_of_nonneg h1t_nn]
          _ ≤ 1 * (R₁ / 2) := mul_le_mul h1t_le (hb₁ s) (abs_nonneg _) zero_le_one
          _ = R₁ * (1 / 2) := by ring
      exact le_of_mul_le_mul_left hmul hR₁
    have hcos_bd : 2 * π * |Real.cos (2 * π * s)| ≤ 1 / 2 := by
      have hmul : R₂ * (2 * π * |Real.cos (2 * π * s)|) ≤ R₂ * (1 / 2) := by
        have heq2 : R₂ * (2 * π * Real.cos (2 * π * s)) = -((1 - t) * deriv e₂ s) := by linarith
        have hpos2 : 0 < R₂ * (2 * π) := mul_pos hR₂ (mul_pos two_pos Real.pi_pos)
        calc R₂ * (2 * π * |Real.cos (2 * π * s)|)
            = |R₂ * (2 * π * Real.cos (2 * π * s))| := by
                rw [← mul_assoc, ← abs_of_pos hpos2, ← abs_mul, mul_assoc]
          _ = |-((1 - t) * deriv e₂ s)| := by rw [heq2]
          _ = (1 - t) * |deriv e₂ s| := by rw [abs_neg, abs_mul, abs_of_nonneg h1t_nn]
          _ ≤ 1 * (R₂ / 2) := mul_le_mul h1t_le (hb₂ s) (abs_nonneg _) zero_le_one
          _ = R₂ * (1 / 2) := by ring
      exact le_of_mul_le_mul_left hmul hR₂
    have hsum1 : 1 ≤ |Real.sin (2 * π * s)| + |Real.cos (2 * π * s)| := by
      have h1 := Real.sin_sq_add_cos_sq (2 * π * s)
      nlinarith [sq_abs (Real.sin (2 * π * s)), sq_abs (Real.cos (2 * π * s)),
                 abs_nonneg (Real.sin (2 * π * s)), abs_nonneg (Real.cos (2 * π * s))]
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    nlinarith

lemma gram_dual_maps {u₁ w₀ u₂ : V} (hu₁_ne : u₁ ≠ 0) (hw₀_orth : dot u₁ w₀ = 0)
    (hw₀_unit : dot w₀ w₀ = 1) (hdist : ‖u₂ - w₀‖ < 1 / 16) :
    ∃ (P₁ P₂ : V →ₗ[ℝ] ℝ) (C₂ : ℝ), 0 ≤ C₂ ∧
      P₁ u₁ = 1 ∧ P₁ u₂ = 0 ∧ P₂ u₁ = 0 ∧ P₂ u₂ = 1 ∧
      (∀ x : V, |P₁ x| ≤ (264 * ‖u₁‖ / dot u₁ u₁) * ‖x‖) ∧
      (∀ x : V, |P₂ x| ≤ C₂ * ‖x‖) := by
  have hu₁_pos : 0 < dot u₁ u₁ := dot_self_pos hu₁_ne
  have hw₀_le1 : ‖w₀‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : (w₀ i) ^ 2 ≤ dot w₀ w₀ := by
      unfold dot
      have hle := Finset.single_le_sum (f := fun j : Fin 4 => w₀ j * w₀ j)
        (fun j _ => mul_self_nonneg (w₀ j)) (Finset.mem_univ i)
      simpa [sq] using hle
    rw [hw₀_unit] at hsq
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact hsq
  have hu₂_norm : ‖u₂‖ ≤ 2 := by
    have := norm_sub_norm_le u₂ w₀; linarith
  have hdot_u2_u2_lb : 1 / 2 ≤ dot u₂ u₂ := by
    have hdiff : dot u₂ u₂ - dot w₀ w₀ = dot (u₂ - w₀) (u₂ - w₀) + 2 * dot w₀ (u₂ - w₀) := by
      simp [dot, Fin.sum_univ_four]; ring
    have h1 := dot_self_nonneg (u₂ - w₀)
    have h2 := abs_dot_le_norm w₀ (u₂ - w₀)
    have h3 : |dot w₀ (u₂ - w₀)| ≤ 1 / 4 := by
      have := norm_nonneg w₀; have := norm_nonneg (u₂ - w₀); nlinarith
    rw [abs_le] at h3; linarith [hw₀_unit]
  have hdot_u2_u2_ub : dot u₂ u₂ ≤ 16 := by
    have h1 := le_of_abs_le (abs_dot_le_norm u₂ u₂); have := norm_nonneg u₂; nlinarith
  have hdot_u1_u2_ub : |dot u₁ u₂| ≤ ‖u₁‖ / 4 := by
    have hsame : dot u₁ u₂ = dot u₁ (u₂ - w₀) := by
      simp [dot, Fin.sum_univ_four] at hw₀_orth ⊢; linarith
    rw [hsame]; have h1 := abs_dot_le_norm u₁ (u₂ - w₀); have := norm_nonneg u₁; nlinarith
  have hu1_norm_sq : ‖u₁‖ ^ 2 ≤ dot u₁ u₁ := by
    have hpi : ∀ i : Fin 4, |u₁ i| ^ 2 ≤ dot u₁ u₁ := by
      intro i; rw [sq_abs]; unfold dot
      have hle := Finset.single_le_sum (f := fun j : Fin 4 => u₁ j * u₁ j)
        (fun j _ => mul_self_nonneg (u₁ j)) (Finset.mem_univ i)
      simpa [sq] using hle
    have hle_sqrt : ‖u₁‖ ≤ Real.sqrt (dot u₁ u₁) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i; rw [Real.norm_eq_abs]; exact Real.le_sqrt_of_sq_le (hpi i)
    nlinarith [Real.sq_sqrt hu₁_pos.le, norm_nonneg u₁, Real.sqrt_nonneg (dot u₁ u₁)]
  let D : ℝ := dot u₁ u₁ * dot u₂ u₂ - (dot u₁ u₂) ^ 2
  have hD_lb : dot u₁ u₁ / 4 ≤ D := by
    have hsq : (dot u₁ u₂) ^ 2 ≤ dot u₁ u₁ / 16 := by
      rw [← sq_abs]; have := abs_nonneg (dot u₁ u₂); have := norm_nonneg u₁; nlinarith
    dsimp only [D]; nlinarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by linarith) hD_lb
  let P₁ : V →ₗ[ℝ] ℝ :=
    { toFun := fun x => (dot u₂ u₂ * dot u₁ x - dot u₁ u₂ * dot u₂ x) / D
      map_add' := fun x y => by simp [dot_add_right]; ring
      map_smul' := fun c x => by simp [dot_smul_right]; ring }
  let P₂ : V →ₗ[ℝ] ℝ :=
    { toFun := fun x => (dot u₁ u₁ * dot u₂ x - dot u₁ u₂ * dot u₁ x) / D
      map_add' := fun x y => by simp [dot_add_right]; ring
      map_smul' := fun c x => by simp [dot_smul_right]; ring }
  let C₂ : ℝ := (8 * dot u₁ u₁ + 4 * |dot u₁ u₂| * ‖u₁‖) / D
  refine ⟨P₁, P₂, C₂,
    div_nonneg (add_nonneg (mul_nonneg (by norm_num) hu₁_pos.le)
      (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (norm_nonneg _))) hD_pos.le,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (dot u₂ u₂ * dot u₁ u₁ - dot u₁ u₂ * dot u₂ u₁) / D = 1
    rw [show dot u₂ u₂ * dot u₁ u₁ - dot u₁ u₂ * dot u₂ u₁ = D by
      rw [dot_comm u₂ u₁]; dsimp only [D]; ring, div_self hD_pos.ne']
  · change (dot u₂ u₂ * dot u₁ u₂ - dot u₁ u₂ * dot u₂ u₂) / D = 0; ring
  · change (dot u₁ u₁ * dot u₂ u₁ - dot u₁ u₂ * dot u₁ u₁) / D = 0
    rw [dot_comm u₂ u₁]; ring
  · change (dot u₁ u₁ * dot u₂ u₂ - dot u₁ u₂ * dot u₁ u₂) / D = 1
    rw [show dot u₁ u₁ * dot u₂ u₂ - dot u₁ u₂ * dot u₁ u₂ = D by dsimp only [D]; ring,
      div_self hD_pos.ne']
  · intro x
    change |(dot u₂ u₂ * dot u₁ x - dot u₁ u₂ * dot u₂ x) / D| ≤ (264 * ‖u₁‖ / dot u₁ u₁) * ‖x‖
    rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
    have htri := abs_sub (dot u₂ u₂ * dot u₁ x) (dot u₁ u₂ * dot u₂ x)
    rw [abs_mul, abs_mul, abs_of_nonneg (dot_self_nonneg u₂)] at htri
    have h1 := abs_dot_le_norm u₁ x
    have h2 := abs_dot_le_norm u₂ x
    have hd2 : |dot u₂ x| ≤ 8 * ‖x‖ := by have := norm_nonneg u₂; have := norm_nonneg x; nlinarith
    have ha : dot u₂ u₂ * |dot u₁ x| ≤ 64 * ‖u₁‖ * ‖x‖ := by
      have := norm_nonneg u₁; have := abs_nonneg (dot u₁ x); nlinarith
    have hb : |dot u₁ u₂| * |dot u₂ x| ≤ 2 * ‖u₁‖ * ‖x‖ := by
      have := abs_nonneg (dot u₁ u₂); have := abs_nonneg (dot u₂ x); nlinarith
    have hcalc : (264 * ‖u₁‖ / dot u₁ u₁) * ‖x‖ * (dot u₁ u₁ / 4) = 66 * ‖u₁‖ * ‖x‖ := by
      field_simp [hu₁_pos.ne']; ring
    have hnn : 0 ≤ (264 * ‖u₁‖ / dot u₁ u₁) * ‖x‖ :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (norm_nonneg u₁)) hu₁_pos.le) (norm_nonneg x)
    have hmul : (264 * ‖u₁‖ / dot u₁ u₁) * ‖x‖ * (dot u₁ u₁ / 4) ≤ (264 * ‖u₁‖ / dot u₁ u₁) * ‖x‖ * D :=
      mul_le_mul_of_nonneg_left hD_lb hnn
    linarith
  · intro x
    change |(dot u₁ u₁ * dot u₂ x - dot u₁ u₂ * dot u₁ x) / D| ≤ C₂ * ‖x‖
    rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
    have htri := abs_sub (dot u₁ u₁ * dot u₂ x) (dot u₁ u₂ * dot u₁ x)
    rw [abs_mul, abs_mul, abs_of_nonneg hu₁_pos.le] at htri
    have h1 := abs_dot_le_norm u₁ x
    have h2 := abs_dot_le_norm u₂ x
    have hd2 : |dot u₂ x| ≤ 8 * ‖x‖ := by have := norm_nonneg u₂; have := norm_nonneg x; nlinarith
    have ha : dot u₁ u₁ * |dot u₂ x| ≤ 8 * dot u₁ u₁ * ‖x‖ := by nlinarith
    have hb : |dot u₁ u₂| * |dot u₁ x| ≤ 4 * |dot u₁ u₂| * ‖u₁‖ * ‖x‖ := by
      have := abs_nonneg (dot u₁ u₂); nlinarith
    have hC2D : C₂ * ‖x‖ * D = (8 * dot u₁ u₁ + 4 * |dot u₁ u₂| * ‖u₁‖) * ‖x‖ := by
      dsimp only [C₂]; field_simp [hD_pos.ne']
    linarith

/-- Every embedded loop in `ℝ⁴` is smoothly isotopic (ignoring action) to the standard circle `(e₀, e₁)`. -/
lemma smoothIsotopic_to_std {γ : ℝ → V} (hγ : IsLoop γ) :
    SmoothIsotopic γ (ellipse (Pi.single 0 1) (Pi.single 1 1)) := by
  have hZ₁ : volume (Set.range (secantMap γ) ∪ Set.range (tangentMap γ) ∪ ({0} : Set V)) = 0 :=
    measure_union_null (measure_union_null (volume_range_secantMap_zero hγ.1)
      (volume_range_tangentMap_zero hγ.1)) (by simp)
  obtain ⟨u₁, hu₁⟩ := exists_avoiding hZ₁
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hu₁
  rcases hu₁ with ⟨⟨hu₁_sec, hu₁_tan⟩, hu₁_ne⟩
  obtain ⟨w₀, hw₀_orth, hw₀_unit⟩ := exists_orth_unit hu₁_ne
  have hu₁_pos : 0 < dot u₁ u₁ := dot_self_pos hu₁_ne
  have hderiv_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, ‖deriv γ s‖ ≤ M := by
    have hcont : Continuous (fun s => ‖deriv γ s‖) := (hγ.1.continuous_deriv (by simp)).norm
    obtain ⟨sM, _, hsM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont.continuousOn
    refine ⟨‖deriv γ sM‖, norm_nonneg _, fun s => ?_⟩
    have hper : deriv γ (s - ⌊s⌋) = deriv γ s := by
      have hγ_int : ∀ (k : ℤ) (x : ℝ), γ (x + k) = γ x := by
        intro k
        induction k using Int.induction_on with
        | zero => intro x; simp
        | succ n ih =>
          intro x
          rw [show x + ((n : ℤ) + 1 : ℤ) = (x + (n : ℤ)) + 1 by push_cast; ring, hγ.2.1, ih]
        | pred n ih =>
          intro x
          have := hγ.2.1 (x + (-(n : ℤ) - 1 : ℤ))
          rw [show x + (-(n : ℤ) - 1 : ℤ) + 1 = x + (-(n : ℤ) : ℤ) by push_cast; ring] at this
          rw [← this, ih]
      have hfun : (fun x => γ (x + ((-⌊s⌋ : ℤ) : ℝ))) = γ := funext (fun x => hγ_int (-⌊s⌋) x)
      have := congr_arg (fun g => deriv g s) hfun
      simpa [deriv_comp_add_const, sub_eq_add_neg] using this
    rw [← hper]
    exact hsM ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  rcases hderiv_bd with ⟨M, hM_nn, hM⟩
  let C₁ : ℝ := 264 * ‖u₁‖ / dot u₁ u₁
  let R₁ : ℝ := 2 * (C₁ * M + 1) + 1
  have hC₁_nn : 0 ≤ C₁ := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg u₁)) hu₁_pos.le
  have hR₁_pos : 0 < R₁ := by nlinarith
  let γ₁ : ℝ → V := fun s => γ s + (R₁ * Real.cos (2 * π * s)) • u₁
  have hstep1 : SmoothIsotopic γ γ₁ :=
    smoothIsotopic_add_smul hγ hu₁_sec hu₁_tan
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
      (fun s => by rw [mul_add, mul_one, Real.cos_add_two_pi])
  have hγ₁ : IsLoop γ₁ := by
    rcases hstep1 with ⟨Γ, _, _, h1, hp⟩
    exact h1 ▸ hp 1 ⟨zero_le_one, le_rfl⟩
  have hZ₂ : volume (Set.range (secantMap γ₁) ∪ Set.range (tangentMap γ₁)) = 0 :=
    measure_union_null (volume_range_secantMap_zero hγ₁.1) (volume_range_tangentMap_zero hγ₁.1)
  obtain ⟨u₂, hu₂_ball, hu₂_avoid⟩ := exists_in_ball_avoiding (w₀ := w₀) (by norm_num : (0 : ℝ) < 1 / 16) hZ₂
  simp only [Set.mem_union, not_or] at hu₂_avoid
  rcases hu₂_avoid with ⟨hu₂_sec, hu₂_tan⟩
  have hdist : ‖u₂ - w₀‖ < 1 / 16 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₂_ball
  obtain ⟨P₁, P₂, C₂, hC₂_nn, hP₁₁, hP₁₂, hP₂₁, hP₂₂, hP₁_bd, hP₂_bd⟩ :=
    gram_dual_maps hu₁_ne hw₀_orth hw₀_unit hdist
  have hb₁ : ∀ s, |deriv (fun x => P₁ (γ x)) s| ≤ R₁ / 2 := by
    intro s
    have hd : deriv (fun x => P₁ (γ x)) s = P₁ (deriv γ s) :=
      ((P₁.toContinuousLinearMap.hasFDerivAt (x := γ s)).comp_hasDerivAt s
        (hγ.1.differentiable (by simp) s).hasDerivAt).deriv
    rw [hd]
    calc |P₁ (deriv γ s)| ≤ C₁ * ‖deriv γ s‖ := hP₁_bd (deriv γ s)
      _ ≤ C₁ * M := mul_le_mul_of_nonneg_left (hM s) hC₁_nn
      _ ≤ R₁ / 2 := by dsimp only [R₁]; linarith
  let R₂ : ℝ := 2 * (C₂ * M + 1) + 1
  have hR₂_pos : 0 < R₂ := by nlinarith
  have hb₂ : ∀ s, |deriv (fun x => P₂ (γ x)) s| ≤ R₂ / 2 := by
    intro s
    have hd : deriv (fun x => P₂ (γ x)) s = P₂ (deriv γ s) :=
      ((P₂.toContinuousLinearMap.hasFDerivAt (x := γ s)).comp_hasDerivAt s
        (hγ.1.differentiable (by simp) s).hasDerivAt).deriv
    rw [hd]
    calc |P₂ (deriv γ s)| ≤ C₂ * ‖deriv γ s‖ := hP₂_bd (deriv γ s)
      _ ≤ C₂ * M := mul_le_mul_of_nonneg_left (hM s) hC₂_nn
      _ ≤ R₂ / 2 := by dsimp only [R₂]; linarith
  let γ₂ : ℝ → V := fun s => γ₁ s + (R₂ * Real.sin (2 * π * s)) • u₂
  have hstep2 : SmoothIsotopic γ₁ γ₂ :=
    smoothIsotopic_add_smul hγ₁ hu₂_sec hu₂_tan
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
      (fun s => by rw [mul_add, mul_one, Real.sin_add_two_pi])
  have hstep3 : SmoothIsotopic γ₂ (ellipse (R₁ • u₁) (R₂ • u₂)) := by
    refine ⟨fun t s => (1 - t) • γ s + (R₁ * Real.cos (2 * π * s)) • u₁ + (R₂ * Real.sin (2 * π * s)) • u₂,
      ?_, ?_, ?_, ?_⟩
    · exact (((contDiff_const.sub contDiff_fst).smul (hγ.1.comp contDiff_snd)).add
        ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))).smul contDiff_const)).add
        ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))).smul contDiff_const)
    · ext s i; simp [γ₂, γ₁]
    · ext s i; simp [ellipse]; ring
    · intro t ht
      exact isLoop_of_proj_bound hγ.1 hγ.2.1 P₁ P₂ hP₁₁ hP₁₂ hP₂₁ hP₂₂ hR₁_pos hR₂_pos hb₁ hb₂ ht
  have hli_end : LinIndep2 (R₁ • u₁) (R₂ • u₂) := by
    intro a b hab
    have h1 := congr_arg P₁ hab
    have h2 := congr_arg P₂ hab
    simp only [map_add, map_smul, smul_eq_mul, map_zero, hP₁₁, hP₁₂, hP₂₁, hP₂₂, mul_one, mul_zero,
      add_zero, zero_add] at h1 h2
    exact ⟨(mul_eq_zero.mp h1).resolve_right hR₁_pos.ne', (mul_eq_zero.mp h2).resolve_right hR₂_pos.ne'⟩
  have hstep4 : SmoothIsotopic (ellipse (R₁ • u₁) (R₂ • u₂))
      (modelLoop (action (ellipse (R₁ • u₁) (R₂ • u₂)))) :=
    SmoothIsotopic.of_isotopic (isotopic_ellipse_model hli_end)
  have hstep5 : SmoothIsotopic (modelLoop (action (ellipse (R₁ • u₁) (R₂ • u₂))))
      (ellipse (Pi.single 0 1) (Pi.single 1 1)) := by
    let c := action (ellipse (R₁ • u₁) (R₂ • u₂)) / π
    refine ⟨fun t s => ellipse (Pi.single 0 1) (Pi.single 1 1 + ((1 - t) * c) • Pi.single 2 1) s,
      ?_, ?_, ?_, ?_⟩
    · unfold ellipse
      exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).smul contDiff_const).add
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).smul
          (contDiff_const.add (((contDiff_const.sub contDiff_fst).mul contDiff_const).smul contDiff_const)))
    · ext s i; simp [modelLoop, c]
    · ext s i; simp
    · intro t _
      apply isLoop_ellipse
      intro p q hpq
      have h0 := congr_fun hpq 0
      have h1 := congr_fun hpq 1
      simp at h0 h1
      exact ⟨h0, h1⟩
  exact (((hstep1.trans hstep2).trans hstep3).trans hstep4).trans hstep5

lemma exists_smooth_isotopy {γ₁ γ₂ : ℝ → V} (hγ₁ : IsLoop γ₁) (hγ₂ : IsLoop γ₂) :
    SmoothIsotopic γ₁ γ₂ :=
  (smoothIsotopic_to_std hγ₁).trans (smoothIsotopic_to_std hγ₂).symm

/-! ### Section 6b: Smooth parametric integrals, periodic bumps, and local symplectic helices -/

lemma deriv_snd_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2)) (t s : ℝ) :
    deriv (F t) s = fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (t, s) (0, 1) := by
  have h1 : HasDerivAt (fun x : ℝ => (t, x)) (0, 1) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  have h2 := ((hF.differentiable (by simp) (t, s)).hasFDerivAt).comp_hasDerivAt s h1
  exact h2.deriv

lemma contDiff_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (F p.1) p.2) := by
  have hfun : (fun p : ℝ × ℝ => deriv (F p.1) p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) p (0, 1) :=
    funext (fun p => deriv_snd_eq_fderiv hF p.1 p.2)
  rw [hfun]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

lemma hasDerivAt_intervalIntegral_smooth {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2)) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..1, F t s)
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (t₀, s) (1, 0)) t₀ := by
  let F' : ℝ → ℝ → ℝ := fun t s => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (t, s) (1, 0)
  have hF'_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F' p.1 p.2) :=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hK : IsCompact (Metric.closedBall t₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall t₀ 1).prod isCompact_Icc
  have hne : (Metric.closedBall t₀ 1 ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(t₀, 0), Metric.mem_closedBall_self zero_le_one, le_rfl, zero_le_one⟩
  obtain ⟨pM, _, hpM⟩ := hK.exists_isMaxOn hne hF'_cd.continuous.norm.continuousOn
  let B : ℝ := ‖F' pM.1 pM.2‖
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ)) (F := F) (F' := F') (x₀ := t₀)
    (s := Metric.closedBall t₀ 1) (bound := fun _ => B)
    (Metric.closedBall_mem_nhds t₀ one_pos)
    (Filter.Eventually.of_forall fun t =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    ((hF'_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s hs t ht => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hs
        exact ⟨hs.1.le, hs.2⟩
      exact hpM (a := (t, s)) ⟨ht, hs'⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s _ t _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x, s)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
      exact ((hF.differentiable (by simp) (t, s)).hasFDerivAt).comp_hasDerivAt t h1)
  exact hres.2

lemma contDiff_intervalIntegral_nat (n : ℕ) :
    ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) →
      ContDiff ℝ n (fun t => ∫ s in (0 : ℝ)..1, F t s) := by
  induction n with
  | zero =>
    intro F hF
    rw [Nat.cast_zero, contDiff_zero]
    have hd : Differentiable ℝ (fun t => ∫ s in (0 : ℝ)..1, F t s) :=
      fun t => (hasDerivAt_intervalIntegral_smooth hF t).differentiableAt
    exact hd.continuous
  | succ n ih =>
    intro F hF
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_intervalIntegral_smooth hF t).differentiableAt, ?_, ?_⟩
    · simp
    · have hder : deriv (fun t => ∫ s in (0 : ℝ)..1, F t s) =
          fun t => ∫ s in (0 : ℝ)..1, fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (t, s) (1, 0) :=
        funext (fun t => (hasDerivAt_intervalIntegral_smooth hF t).deriv)
      rw [hder]
      exact ih ((hF.fderiv_right (by simp)).clm_apply contDiff_const)

lemma contDiff_intervalIntegral {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => ∫ s in (0 : ℝ)..1, F t s) :=
  contDiff_infty.mpr (fun n => contDiff_intervalIntegral_nat n hF)

lemma contDiff_action_param {Γ : ℝ → ℝ → V}
    (hΓ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ p.1 p.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => action (Γ t)) := by
  have hfun : (fun t => action (Γ t)) = fun t => ∫ s in (0 : ℝ)..1, ω (Γ t s) (deriv (Γ t) s) := by
    ext t
    exact action_eq_integral_ω ((hΓ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
  rw [hfun]
  have hdΓ := contDiff_deriv_snd hΓ
  refine contDiff_intervalIntegral ?_
  unfold ω
  exact (((contDiff_apply ℝ ℝ 0).comp hΓ).mul ((contDiff_apply ℝ ℝ 2).comp hdΓ)).add
    (((contDiff_apply ℝ ℝ 1).comp hΓ).mul ((contDiff_apply ℝ ℝ 3).comp hdΓ))

/-- Core smooth bump supported in `(a + (b-a)/4, b - (b-a)/4)`. -/
def bumpCore (a b s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (a + (b - a) / 4)) / ((b - a) / 4)) *
    Real.smoothTransition (((b - (b - a) / 4) - s) / ((b - a) / 4))

/-- 1-periodic smooth bump function supported in `(a + (b-a)/4, b - (b-a)/4) + ℤ`. -/
def bump (a b s : ℝ) : ℝ := bumpCore a b (s - ⌊s⌋)

lemma bumpCore_contDiff (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bumpCore a b) := by
  unfold bumpCore
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

lemma bumpCore_nonneg (a b s : ℝ) : 0 ≤ bumpCore a b s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma bumpCore_le_one (a b s : ℝ) : bumpCore a b s ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg ((s - (a + (b - a) / 4)) / ((b - a) / 4))
  have h2 := Real.smoothTransition.le_one ((s - (a + (b - a) / 4)) / ((b - a) / 4))
  have h3 := Real.smoothTransition.nonneg (((b - (b - a) / 4) - s) / ((b - a) / 4))
  have h4 := Real.smoothTransition.le_one (((b - (b - a) / 4) - s) / ((b - a) / 4))
  unfold bumpCore; nlinarith

lemma bumpCore_eq_zero_of_le {a b s : ℝ} (hab : a < b) (hs : s ≤ a + (b - a) / 4) :
    bumpCore a b s = 0 := by
  unfold bumpCore
  have hr : 0 < (b - a) / 4 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le), zero_mul]

lemma bumpCore_eq_zero_of_ge {a b s : ℝ} (hab : a < b) (hs : b - (b - a) / 4 ≤ s) :
    bumpCore a b s = 0 := by
  unfold bumpCore
  have hr : 0 < (b - a) / 4 := by linarith
  have h0 : Real.smoothTransition (((b - (b - a) / 4) - s) / ((b - a) / 4)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  rw [h0, mul_zero]

lemma bumpCore_mid {a b : ℝ} (hab : a < b) : bumpCore a b ((a + b) / 2) = 1 := by
  unfold bumpCore
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h1 : ((a + b) / 2 - (a + (b - a) / 4)) / ((b - a) / 4) = 1 := by
    have : (a + b) / 2 - (a + (b - a) / 4) = (b - a) / 4 := by ring
    rw [this, div_self (by linarith)]
  have h2 : (b - (b - a) / 4 - (a + b) / 2) / ((b - a) / 4) = 1 := by
    have : b - (b - a) / 4 - (a + b) / 2 = (b - a) / 4 := by ring
    rw [this, div_self (by linarith)]
  rw [h1, h2, Real.smoothTransition.one_of_one_le le_rfl, mul_one]

lemma bump_periodic (a b s : ℝ) : bump a b (s + 1) = bump a b s := by
  unfold bump
  have hfl : ⌊s + 1⌋ = ⌊s⌋ + 1 := Int.floor_add_one s
  rw [hfl]; push_cast; ring_nf

lemma bump_nonneg (a b s : ℝ) : 0 ≤ bump a b s := bumpCore_nonneg _ _ _
lemma bump_le_one (a b s : ℝ) : bump a b s ≤ 1 := bumpCore_le_one _ _ _

lemma bump_eq_core_of_Ico {a b s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : bump a b s = bumpCore a b s := by
  unfold bump
  have hfl : ⌊s⌋ = 0 := Int.floor_eq_zero_iff.mpr hs
  rw [hfl]; simp

lemma bump_eq_zero_of_not_Ioo {a b s : ℝ} (hab : a < b) (hs : s ∈ Ico (0 : ℝ) 1)
    (hnot : s ∉ Ioo (a + (b - a) / 4) (b - (b - a) / 4)) : bump a b s = 0 := by
  rw [bump_eq_core_of_Ico hs]
  simp only [Set.mem_Ioo, not_and, not_lt] at hnot
  by_cases h1 : s ≤ a + (b - a) / 4
  · exact bumpCore_eq_zero_of_le hab h1
  · exact bumpCore_eq_zero_of_ge hab (hnot (lt_of_not_ge h1))

lemma bump_contDiff {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (bump a b) := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  by_cases hint : (⌊s₀⌋ : ℝ) < s₀
  · have hU : IsOpen (Ioo (⌊s₀⌋ : ℝ) ((⌊s₀⌋ : ℝ) + 1)) := isOpen_Ioo
    have hmem : s₀ ∈ Ioo (⌊s₀⌋ : ℝ) ((⌊s₀⌋ : ℝ) + 1) := ⟨hint, Int.lt_floor_add_one s₀⟩
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => bumpCore a b (x - (⌊s₀⌋ : ℝ))) s₀ :=
      ((bumpCore_contDiff a b).comp (contDiff_id.sub contDiff_const)).contDiffAt
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hmem] with x hx
    have hfl : ⌊x⌋ = ⌊s₀⌋ := Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
    simp [bump, hfl]
  · have hs₀_eq : s₀ = (⌊s₀⌋ : ℝ) := le_antisymm (le_of_not_gt hint) (Int.floor_le s₀)
    let k : ℤ := ⌊s₀⌋
    have hU : IsOpen (Ioo ((k : ℝ) - (1 - b)) ((k : ℝ) + a)) := isOpen_Ioo
    have hmem : s₀ ∈ Ioo ((k : ℝ) - (1 - b)) ((k : ℝ) + a) := by
      rw [hs₀_eq]; constructor <;> linarith
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hmem] with x hx
    unfold bump
    by_cases hxk : (k : ℝ) ≤ x
    · have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hxk, by linarith [hx.2]⟩
      rw [hfl]
      exact bumpCore_eq_zero_of_le hab (by linarith [hx.2])
    · have hlt : x < (k : ℝ) := lt_of_not_ge hxk
      have hfl : ⌊x⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩
      rw [hfl]; push_cast
      exact bumpCore_eq_zero_of_ge hab (by linarith [hx.1])

lemma bump_integral_sq_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    0 < ∫ s in (0 : ℝ)..1, (bump a b s) ^ 2 := by
  have hcont : ContinuousOn (fun s => (bump a b s) ^ 2) (Icc 0 1) :=
    ((bump_contDiff ha hab hb).continuous.pow 2).continuousOn
  refine intervalIntegral.integral_pos zero_lt_one hcont (fun s _ => sq_nonneg _) ?_
  refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  have hmid_ico : (a + b) / 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [bump_eq_core_of_Ico hmid_ico, bumpCore_mid hab]
  norm_num

/-- Complementary symplectic coordinate pair `(p, q)` with `p ≠ j`, `q ≠ j`, and `Ω e_p e_q = 1`. -/
def compPair (j : Fin 4) : Fin 4 × Fin 4 :=
  if j = 0 ∨ j = 2 then (1, 3) else (0, 2)

lemma compPair_ne_fst (j : Fin 4) : (compPair j).1 ≠ j := by fin_cases j <;> decide
lemma compPair_ne_snd (j : Fin 4) : (compPair j).2 ≠ j := by fin_cases j <;> decide
lemma compPair_ne (j : Fin 4) : (compPair j).1 ≠ (compPair j).2 := by fin_cases j <;> decide

lemma Ω_compPair (j : Fin 4) :
    Ω (Pi.single (compPair j).1 (1 : ℝ)) (Pi.single (compPair j).2 (1 : ℝ)) = 1 := by
  fin_cases j <;> simp [compPair, Ω, ω]

/-- High-frequency rotated cosine and sine. -/
def phiN (N : ℕ) (c d s : ℝ) : ℝ :=
  c * Real.cos (2 * π * (N : ℝ) * s) + d * Real.sin (2 * π * (N : ℝ) * s)

def phiNPerp (N : ℕ) (c d s : ℝ) : ℝ :=
  -d * Real.cos (2 * π * (N : ℝ) * s) + c * Real.sin (2 * π * (N : ℝ) * s)

lemma phiN_contDiff (N : ℕ) (c d : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (phiN N c d) :=
  (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

lemma phiNPerp_contDiff (N : ℕ) (c d : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (phiNPerp N c d) :=
  (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

lemma cos_add_nat_two_pi (N : ℕ) (x : ℝ) : Real.cos (x + (N : ℝ) * (2 * π)) = Real.cos x := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_two_pi, ih]

lemma sin_add_nat_two_pi (N : ℕ) (x : ℝ) : Real.sin (x + (N : ℝ) * (2 * π)) = Real.sin x := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_two_pi, ih]

lemma phiN_periodic (N : ℕ) (c d s : ℝ) : phiN N c d (s + 1) = phiN N c d s := by
  unfold phiN
  have h : 2 * π * (N : ℝ) * (s + 1) = 2 * π * (N : ℝ) * s + (N : ℝ) * (2 * π) := by ring
  rw [h, cos_add_nat_two_pi, sin_add_nat_two_pi]

lemma phiNPerp_periodic (N : ℕ) (c d s : ℝ) : phiNPerp N c d (s + 1) = phiNPerp N c d s := by
  unfold phiNPerp
  have h : 2 * π * (N : ℝ) * (s + 1) = 2 * π * (N : ℝ) * s + (N : ℝ) * (2 * π) := by ring
  rw [h, cos_add_nat_two_pi, sin_add_nat_two_pi]

lemma abs_phiN_le {c d : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) (N : ℕ) (s : ℝ) :
    |phiN N c d s| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  unfold phiN
  have h1 := Real.sin_sq_add_cos_sq (2 * π * (N : ℝ) * s)
  nlinarith [sq_nonneg (c * Real.sin (2 * π * (N : ℝ) * s) - d * Real.cos (2 * π * (N : ℝ) * s))]

lemma abs_phiNPerp_le {c d : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) (N : ℕ) (s : ℝ) :
    |phiNPerp N c d s| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  unfold phiNPerp
  have h1 := Real.sin_sq_add_cos_sq (2 * π * (N : ℝ) * s)
  nlinarith [sq_nonneg (c * Real.cos (2 * π * (N : ℝ) * s) + d * Real.sin (2 * π * (N : ℝ) * s))]

lemma deriv_phiN (N : ℕ) (c d s : ℝ) :
    deriv (phiN N c d) s = -(2 * π * (N : ℝ)) * phiNPerp N c d s := by
  have hlin : HasDerivAt (fun x : ℝ => 2 * π * (N : ℝ) * x) (2 * π * (N : ℝ)) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π * (N : ℝ))
  have hc : HasDerivAt (fun x => c * Real.cos (2 * π * (N : ℝ) * x))
      (c * (-Real.sin (2 * π * (N : ℝ) * s) * (2 * π * (N : ℝ)))) s :=
    ((Real.hasDerivAt_cos (2 * π * (N : ℝ) * s)).comp s hlin).const_mul c
  have hs : HasDerivAt (fun x => d * Real.sin (2 * π * (N : ℝ) * x))
      (d * (Real.cos (2 * π * (N : ℝ) * s) * (2 * π * (N : ℝ)))) s :=
    ((Real.hasDerivAt_sin (2 * π * (N : ℝ) * s)).comp s hlin).const_mul d
  have hsum : HasDerivAt (phiN N c d)
      (c * (-Real.sin (2 * π * (N : ℝ) * s) * (2 * π * (N : ℝ))) +
       d * (Real.cos (2 * π * (N : ℝ) * s) * (2 * π * (N : ℝ)))) s := hc.fun_add hs
  rw [hsum.deriv]
  unfold phiNPerp; ring

/-- Exact action formula when adding a two-channel symplectic helix to a smooth loop `γ`. -/
lemma helix_action_formula {γ : ℝ → V} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγp : ∀ s, γ (s + 1) = γ s)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχp : ∀ s, χ (s + 1) = χ s)
    (j : Fin 4) (N : ℕ) (c d u v : ℝ) :
    let ep : V := Pi.single (compPair j).1 1
    let eq : V := Pi.single (compPair j).2 1
    let f : ℝ → ℝ := fun s => χ s * phiN N c d s
    let g : ℝ → ℝ := fun s => χ s * phiNPerp N c d s
    action (fun s => γ s + (u * f s) • ep + (v * g s) • eq) =
      action γ +
        u * (∫ s in (0 : ℝ)..1, f s * Ω ep (deriv γ s)) +
        v * (∫ s in (0 : ℝ)..1, g s * Ω eq (deriv γ s)) +
        (u * v) * (- ∫ s in (0 : ℝ)..1, g s * deriv f s) := by
  intro ep eq f g
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := hχ.mul (phiN_contDiff N c d)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hχ.mul (phiNPerp_contDiff N c d)
  have hf_p : ∀ s, f (s + 1) = f s := fun s => by simp [f, hχp s, phiN_periodic]
  have hg_p : ∀ s, g (s + 1) = g s := fun s => by simp [g, hχp s, phiNPerp_periodic]
  let γ1 : ℝ → V := fun s => γ s + (u * f s) • ep
  have hγ1_cd : ContDiff ℝ (⊤ : ℕ∞) γ1 := hγ.add ((contDiff_const.mul hf_cd).smul contDiff_const)
  have hγ1_p : ∀ s, γ1 (s + 1) = γ1 s := fun s => by simp [γ1, hγp s, hf_p s]
  have hact1 : action γ1 = action γ + u * (∫ s in (0 : ℝ)..1, f s * Ω ep (deriv γ s)) := by
    rw [action_add_smul hγ hγp (contDiff_const.mul hf_cd) (fun s => by simp [hf_p s]) ep]
    have hfun : (fun s => (u * f s) * Ω ep (deriv γ s)) = fun s => u * (f s * Ω ep (deriv γ s)) := by
      ext s; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hact2 : action (fun s => γ1 s + (v * g s) • eq) =
      action γ1 + ∫ s in (0 : ℝ)..1, (v * g s) * Ω eq (deriv γ1 s) :=
    action_add_smul hγ1_cd hγ1_p (contDiff_const.mul hg_cd) (fun s => by simp [hg_p s]) eq
  have hderiv1 : ∀ s, deriv γ1 s = deriv γ s + (u * deriv f s) • ep := fun s =>
    ((hγ.differentiable (by simp) s).hasDerivAt.fun_add
      (((hf_cd.differentiable (by simp) s).hasDerivAt.const_mul u).smul_const ep)).deriv
  have hΩqp : Ω eq ep = -1 := by rw [Ω_skew, Ω_compPair j]
  have hsplit : ∀ s, (v * g s) * Ω eq (deriv γ1 s) =
      v * (g s * Ω eq (deriv γ s)) + (u * v) * (-(g s * deriv f s)) := by
    intro s
    rw [hderiv1 s, Ω_add_right, Ω_smul_right, hΩqp]
    ring
  have hcont1 : Continuous (fun s => v * (g s * Ω eq (deriv γ s))) := by
    refine continuous_const.mul (hg_cd.continuous.mul ?_)
    unfold Ω ω
    have hd := hγ.continuous_deriv (by simp)
    exact ((continuous_const.mul ((continuous_apply 2).comp hd)).add
      (continuous_const.mul ((continuous_apply 3).comp hd))).sub
      ((((continuous_apply 0).comp hd).mul continuous_const).add
        (((continuous_apply 1).comp hd).mul continuous_const))
  have hcont2 : Continuous (fun s => (u * v) * (-(g s * deriv f s))) :=
    continuous_const.mul (hg_cd.continuous.mul (hf_cd.continuous_deriv (by simp))).neg
  have hgoal_eq : (fun s => γ s + (u * f s) • ep + (v * g s) • eq) = fun s => γ1 s + (v * g s) • eq := rfl
  rw [hgoal_eq, hact2, hact1]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_neg]
  ring

/-- Integration-by-parts asymptotic lower bound on the self-action coefficient `A_N` of a helix. -/
lemma helix_AN_lower_bound {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχp : ∀ s, χ (s + 1) = χ s)
    {c d : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) {N : ℕ} (hN : 1 ≤ N) :
    π * (N : ℝ) * (∫ s in (0 : ℝ)..1, (χ s) ^ 2) -
        (∫ s in (0 : ℝ)..1, (|deriv (fun x => (χ x) ^ 2) s| + |χ s * deriv χ s|)) ≤
      - ∫ s in (0 : ℝ)..1, (χ s * phiNPerp N c d s) * deriv (fun x => χ x * phiN N c d x) s := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have h4piN : (0 : ℝ) < 4 * π * (N : ℝ) := by positivity
  let F : ℝ → ℝ := fun s => (χ s) ^ 2
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F := hχ.pow 2
  have hF_p : ∀ s, F (s + 1) = F s := fun s => by simp [F, hχp s]
  have hF_d := hF_cd.differentiable (by simp)
  -- Integration by parts for `F * cos(4πNs)` and `F * sin(4πNs)`.
  have hibp_cos : ∫ s in (0 : ℝ)..1, F s * Real.cos (4 * π * (N : ℝ) * s) =
      -(1 / (4 * π * (N : ℝ))) * ∫ s in (0 : ℝ)..1, deriv F s * Real.sin (4 * π * (N : ℝ) * s) := by
    have hP_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => F x * Real.sin (4 * π * (N : ℝ) * x)) :=
      hF_cd.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    have hP_p : ∀ s, F (s + 1) * Real.sin (4 * π * (N : ℝ) * (s + 1)) = F s * Real.sin (4 * π * (N : ℝ) * s) := by
      intro s; rw [hF_p s]
      have : 4 * π * (N : ℝ) * (s + 1) = 4 * π * (N : ℝ) * s + ((2 * N : ℕ) : ℝ) * (2 * π) := by
        push_cast; ring
      rw [this, sin_add_nat_two_pi]
    have hder : ∀ s, deriv (fun x => F x * Real.sin (4 * π * (N : ℝ) * x)) s =
        deriv F s * Real.sin (4 * π * (N : ℝ) * s) +
          (4 * π * (N : ℝ)) * (F s * Real.cos (4 * π * (N : ℝ) * s)) := by
      intro s
      have hlin : HasDerivAt (fun x : ℝ => 4 * π * (N : ℝ) * x) (4 * π * (N : ℝ)) s := by
        simpa using (hasDerivAt_id s).const_mul (4 * π * (N : ℝ))
      have hsin : HasDerivAt (fun x => Real.sin (4 * π * (N : ℝ) * x))
          (Real.cos (4 * π * (N : ℝ) * s) * (4 * π * (N : ℝ))) s :=
        (Real.hasDerivAt_sin (4 * π * (N : ℝ) * s)).comp s hlin
      have h1 := (hF_d s).hasDerivAt.fun_mul hsin
      rw [h1.deriv]; ring
    have h0 := integral_deriv_periodic hP_cd hP_p
    simp_rw [hder] at h0
    have hc1 : Continuous (fun s => deriv F s * Real.sin (4 * π * (N : ℝ) * s)) :=
      (hF_cd.continuous_deriv (by simp)).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hc2 : Continuous (fun s => (4 * π * (N : ℝ)) * (F s * Real.cos (4 * π * (N : ℝ) * s))) :=
      continuous_const.mul (hF_cd.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul] at h0
    have hmul : (4 * π * (N : ℝ)) * ∫ s in (0 : ℝ)..1, F s * Real.cos (4 * π * (N : ℝ) * s) =
        -(∫ s in (0 : ℝ)..1, deriv F s * Real.sin (4 * π * (N : ℝ) * s)) := by linarith
    calc ∫ s in (0 : ℝ)..1, F s * Real.cos (4 * π * (N : ℝ) * s)
        = (4 * π * (N : ℝ)) * (∫ s in (0 : ℝ)..1, F s * Real.cos (4 * π * (N : ℝ) * s)) / (4 * π * (N : ℝ)) :=
          (mul_div_cancel_left₀ _ h4piN.ne').symm
      _ = -(∫ s in (0 : ℝ)..1, deriv F s * Real.sin (4 * π * (N : ℝ) * s)) / (4 * π * (N : ℝ)) := by rw [hmul]
      _ = -(1 / (4 * π * (N : ℝ))) * ∫ s in (0 : ℝ)..1, deriv F s * Real.sin (4 * π * (N : ℝ) * s) := by ring
  have hibp_sin : ∫ s in (0 : ℝ)..1, F s * Real.sin (4 * π * (N : ℝ) * s) =
      (1 / (4 * π * (N : ℝ))) * ∫ s in (0 : ℝ)..1, deriv F s * Real.cos (4 * π * (N : ℝ) * s) := by
    have hP_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => F x * Real.cos (4 * π * (N : ℝ) * x)) :=
      hF_cd.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hP_p : ∀ s, F (s + 1) * Real.cos (4 * π * (N : ℝ) * (s + 1)) = F s * Real.cos (4 * π * (N : ℝ) * s) := by
      intro s; rw [hF_p s]
      have : 4 * π * (N : ℝ) * (s + 1) = 4 * π * (N : ℝ) * s + ((2 * N : ℕ) : ℝ) * (2 * π) := by
        push_cast; ring
      rw [this, cos_add_nat_two_pi]
    have hder : ∀ s, deriv (fun x => F x * Real.cos (4 * π * (N : ℝ) * x)) s =
        deriv F s * Real.cos (4 * π * (N : ℝ) * s) -
          (4 * π * (N : ℝ)) * (F s * Real.sin (4 * π * (N : ℝ) * s)) := by
      intro s
      have hlin : HasDerivAt (fun x : ℝ => 4 * π * (N : ℝ) * x) (4 * π * (N : ℝ)) s := by
        simpa using (hasDerivAt_id s).const_mul (4 * π * (N : ℝ))
      have hcos : HasDerivAt (fun x => Real.cos (4 * π * (N : ℝ) * x))
          (-Real.sin (4 * π * (N : ℝ) * s) * (4 * π * (N : ℝ))) s :=
        (Real.hasDerivAt_cos (4 * π * (N : ℝ) * s)).comp s hlin
      have h1 := (hF_d s).hasDerivAt.fun_mul hcos
      rw [h1.deriv]; ring
    have h0 := integral_deriv_periodic hP_cd hP_p
    simp_rw [hder] at h0
    have hc1 : Continuous (fun s => deriv F s * Real.cos (4 * π * (N : ℝ) * s)) :=
      (hF_cd.continuous_deriv (by simp)).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hc2 : Continuous (fun s => (4 * π * (N : ℝ)) * (F s * Real.sin (4 * π * (N : ℝ) * s))) :=
      continuous_const.mul (hF_cd.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul] at h0
    have hmul : (4 * π * (N : ℝ)) * ∫ s in (0 : ℝ)..1, F s * Real.sin (4 * π * (N : ℝ) * s) =
        ∫ s in (0 : ℝ)..1, deriv F s * Real.cos (4 * π * (N : ℝ) * s) := by linarith
    calc ∫ s in (0 : ℝ)..1, F s * Real.sin (4 * π * (N : ℝ) * s)
        = (4 * π * (N : ℝ)) * (∫ s in (0 : ℝ)..1, F s * Real.sin (4 * π * (N : ℝ) * s)) / (4 * π * (N : ℝ)) :=
          (mul_div_cancel_left₀ _ h4piN.ne').symm
      _ = (∫ s in (0 : ℝ)..1, deriv F s * Real.cos (4 * π * (N : ℝ) * s)) / (4 * π * (N : ℝ)) := by rw [hmul]
      _ = (1 / (4 * π * (N : ℝ))) * ∫ s in (0 : ℝ)..1, deriv F s * Real.cos (4 * π * (N : ℝ) * s) := by ring
  -- Expand the integrand.
  have hpoint : ∀ s, -((χ s * phiNPerp N c d s) * deriv (fun x => χ x * phiN N c d x) s) =
      (π * (N : ℝ)) * F s +
      (π * (N : ℝ) * (d ^ 2 - c ^ 2)) * (F s * Real.cos (4 * π * (N : ℝ) * s)) +
      (-(2 * π * (N : ℝ) * c * d)) * (F s * Real.sin (4 * π * (N : ℝ) * s)) +
      (-(χ s * deriv χ s * (phiNPerp N c d s * phiN N c d s))) := by
    intro s
    have hd : deriv (fun x => χ x * phiN N c d x) s =
        deriv χ s * phiN N c d s + χ s * (-(2 * π * (N : ℝ)) * phiNPerp N c d s) := by
      have h1 := (hχ.differentiable (by simp) s).hasDerivAt.fun_mul
        ((phiN_contDiff N c d).differentiable (by simp) s).hasDerivAt
      rw [h1.deriv, deriv_phiN]
    rw [hd]
    have hcos2 : Real.cos (4 * π * (N : ℝ) * s) = 2 * Real.cos (2 * π * (N : ℝ) * s) ^ 2 - 1 := by
      rw [show 4 * π * (N : ℝ) * s = 2 * (2 * π * (N : ℝ) * s) by ring, Real.cos_two_mul]
    have hsin2 : Real.sin (4 * π * (N : ℝ) * s) =
        2 * Real.sin (2 * π * (N : ℝ) * s) * Real.cos (2 * π * (N : ℝ) * s) := by
      rw [show 4 * π * (N : ℝ) * s = 2 * (2 * π * (N : ℝ) * s) by ring, Real.sin_two_mul]
    have hsc1 := Real.sin_sq_add_cos_sq (2 * π * (N : ℝ) * s)
    have hsq_perp : phiNPerp N c d s ^ 2 =
        1 / 2 + (1 / 2) * (d ^ 2 - c ^ 2) * Real.cos (4 * π * (N : ℝ) * s) -
          c * d * Real.sin (4 * π * (N : ℝ) * s) := by
      rw [hcos2, hsin2]; unfold phiNPerp
      nlinarith [hcd, hsc1]
    dsimp only [F]
    calc -((χ s * phiNPerp N c d s) * (deriv χ s * phiN N c d s + χ s * (-(2 * π * (N : ℝ)) * phiNPerp N c d s)))
        = (2 * π * (N : ℝ) * χ s ^ 2) * phiNPerp N c d s ^ 2 +
            (-(χ s * deriv χ s * (phiNPerp N c d s * phiN N c d s))) := by ring
      _ = (2 * π * (N : ℝ) * χ s ^ 2) *
            (1 / 2 + (1 / 2) * (d ^ 2 - c ^ 2) * Real.cos (4 * π * (N : ℝ) * s) -
              c * d * Real.sin (4 * π * (N : ℝ) * s)) +
            (-(χ s * deriv χ s * (phiNPerp N c d s * phiN N c d s))) := by rw [hsq_perp]
      _ = (π * (N : ℝ)) * χ s ^ 2 +
          (π * (N : ℝ) * (d ^ 2 - c ^ 2)) * (χ s ^ 2 * Real.cos (4 * π * (N : ℝ) * s)) +
          (-(2 * π * (N : ℝ) * c * d)) * (χ s ^ 2 * Real.sin (4 * π * (N : ℝ) * s)) +
          (-(χ s * deriv χ s * (phiNPerp N c d s * phiN N c d s))) := by ring
  have hi1 : IntervalIntegrable (fun s => (π * (N : ℝ)) * F s) volume 0 1 :=
    (continuous_const.mul hF_cd.continuous).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun s => (π * (N : ℝ) * (d ^ 2 - c ^ 2)) * (F s * Real.cos (4 * π * (N : ℝ) * s))) volume 0 1 :=
    (continuous_const.mul (hF_cd.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun s => (-(2 * π * (N : ℝ) * c * d)) * (F s * Real.sin (4 * π * (N : ℝ) * s))) volume 0 1 :=
    (continuous_const.mul (hF_cd.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun s => -(χ s * deriv χ s * (phiNPerp N c d s * phiN N c d s))) volume 0 1 :=
    ((hχ.continuous.mul (hχ.continuous_deriv (by simp))).mul
      ((phiNPerp_contDiff N c d).continuous.mul (phiN_contDiff N c d).continuous)).neg.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_neg]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hibp_cos, hibp_sin]
  have hbd_sin : |∫ s in (0 : ℝ)..1, deriv F s * Real.sin (4 * π * (N : ℝ) * s)| ≤
      ∫ s in (0 : ℝ)..1, |deriv F s| := by
    calc |∫ s in (0 : ℝ)..1, deriv F s * Real.sin (4 * π * (N : ℝ) * s)|
        ≤ ∫ s in (0 : ℝ)..1, |deriv F s * Real.sin (4 * π * (N : ℝ) * s)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, |deriv F s| := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (((hF_cd.continuous_deriv (by simp)).mul
              (Real.continuous_sin.comp (continuous_const.mul continuous_id))).abs.intervalIntegrable 0 1)
            ((hF_cd.continuous_deriv (by simp)).abs.intervalIntegrable 0 1) (fun s _ => ?_)
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hbd_cos : |∫ s in (0 : ℝ)..1, deriv F s * Real.cos (4 * π * (N : ℝ) * s)| ≤
      ∫ s in (0 : ℝ)..1, |deriv F s| := by
    calc |∫ s in (0 : ℝ)..1, deriv F s * Real.cos (4 * π * (N : ℝ) * s)|
        ≤ ∫ s in (0 : ℝ)..1, |deriv F s * Real.cos (4 * π * (N : ℝ) * s)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, |deriv F s| := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (((hF_cd.continuous_deriv (by simp)).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id))).abs.intervalIntegrable 0 1)
            ((hF_cd.continuous_deriv (by simp)).abs.intervalIntegrable 0 1) (fun s _ => ?_)
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hbd4 : |∫ s in (0 : ℝ)..1, -(χ s * deriv χ s * (phiNPerp N c d s * phiN N c d s))| ≤
      ∫ s in (0 : ℝ)..1, |χ s * deriv χ s| := by
    calc |∫ s in (0 : ℝ)..1, -(χ s * deriv χ s * (phiNPerp N c d s * phiN N c d s))|
        ≤ ∫ s in (0 : ℝ)..1, |-(χ s * deriv χ s * (phiNPerp N c d s * phiN N c d s))| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, |χ s * deriv χ s| := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((((hχ.continuous.mul (hχ.continuous_deriv (by simp))).mul
              ((phiNPerp_contDiff N c d).continuous.mul (phiN_contDiff N c d).continuous)).neg).abs.intervalIntegrable 0 1)
            ((hχ.continuous.mul (hχ.continuous_deriv (by simp))).abs.intervalIntegrable 0 1) (fun s _ => ?_)
          rw [abs_neg, abs_mul]
          have h1 := abs_phiNPerp_le hcd N s
          have h2 := abs_phiN_le hcd N s
          have hmul : |phiNPerp N c d s * phiN N c d s| ≤ 1 := by
            rw [abs_mul]; nlinarith [abs_nonneg (phiNPerp N c d s), abs_nonneg (phiN N c d s)]
          exact mul_le_of_le_one_right (abs_nonneg _) hmul
  have hterm2 : |(π * (N : ℝ) * (d ^ 2 - c ^ 2)) * (-(1 / (4 * π * (N : ℝ))) *
      ∫ s in (0 : ℝ)..1, deriv F s * Real.sin (4 * π * (N : ℝ) * s))| ≤
      (1 / 4) * ∫ s in (0 : ℝ)..1, |deriv F s| := by
    have hsimp : (π * (N : ℝ) * (d ^ 2 - c ^ 2)) * (-(1 / (4 * π * (N : ℝ))) *
        ∫ s in (0 : ℝ)..1, deriv F s * Real.sin (4 * π * (N : ℝ) * s)) =
        -((d ^ 2 - c ^ 2) / 4) * ∫ s in (0 : ℝ)..1, deriv F s * Real.sin (4 * π * (N : ℝ) * s) := by
      field_simp [Real.pi_ne_zero, hNpos.ne']
    rw [hsimp, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hdc : |d ^ 2 - c ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg c, sq_nonneg d]
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, |deriv F s| :=
      intervalIntegral.integral_nonneg zero_le_one (fun s _ => abs_nonneg _)
    nlinarith [abs_nonneg (∫ s in (0 : ℝ)..1, deriv F s * Real.sin (4 * π * (N : ℝ) * s))]
  have hterm3 : |(-(2 * π * (N : ℝ) * c * d)) * ((1 / (4 * π * (N : ℝ))) *
      ∫ s in (0 : ℝ)..1, deriv F s * Real.cos (4 * π * (N : ℝ) * s))| ≤
      (1 / 4) * ∫ s in (0 : ℝ)..1, |deriv F s| := by
    have hsimp : (-(2 * π * (N : ℝ) * c * d)) * ((1 / (4 * π * (N : ℝ))) *
        ∫ s in (0 : ℝ)..1, deriv F s * Real.cos (4 * π * (N : ℝ) * s)) =
        -(c * d / 2) * ∫ s in (0 : ℝ)..1, deriv F s * Real.cos (4 * π * (N : ℝ) * s) := by
      field_simp [Real.pi_ne_zero, hNpos.ne']; ring
    rw [hsimp, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2cd : |c * d| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (c - d), sq_nonneg (c + d)]
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, |deriv F s| :=
      intervalIntegral.integral_nonneg zero_le_one (fun s _ => abs_nonneg _)
    nlinarith [abs_nonneg (∫ s in (0 : ℝ)..1, deriv F s * Real.cos (4 * π * (N : ℝ) * s))]
  have hsum_int : ∫ s in (0 : ℝ)..1, (|deriv F s| + |χ s * deriv χ s|) =
      (∫ s in (0 : ℝ)..1, |deriv F s|) + ∫ s in (0 : ℝ)..1, |χ s * deriv χ s| :=
    intervalIntegral.integral_add
      ((hF_cd.continuous_deriv (by simp)).abs.intervalIntegrable 0 1)
      ((hχ.continuous.mul (hχ.continuous_deriv (by simp))).abs.intervalIntegrable 0 1)
  have hnnF : 0 ≤ ∫ s in (0 : ℝ)..1, |deriv F s| :=
    intervalIntegral.integral_nonneg zero_le_one (fun s _ => abs_nonneg _)
  rw [hsum_int]
  rw [abs_le] at hterm2 hterm3 hbd4
  linarith

/-- Action is additive for two perturbations with disjoint open supports in `(0, 1)`. -/
lemma action_add_disjoint {γ h₁ h₂ : ℝ → V}
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hh₁ : ContDiff ℝ (⊤ : ℕ∞) h₁) (hh₂ : ContDiff ℝ (⊤ : ℕ∞) h₂)
    (hdisj : ∀ s ∈ Icc (0 : ℝ) 1, (h₁ s = 0 ∧ deriv h₁ s = 0) ∨ (h₂ s = 0 ∧ deriv h₂ s = 0)) :
    action (fun s => γ s + h₁ s + h₂ s) = action (fun s => γ s + h₁ s) + action (fun s => γ s + h₂ s) - action γ := by
  have hγd := hγ.differentiable (by simp)
  have h1d := hh₁.differentiable (by simp)
  have h2d := hh₂.differentiable (by simp)
  rw [action_eq_integral_ω ((hγ.add hh₁).add hh₂ |>.differentiable (by simp)),
      action_eq_integral_ω ((hγ.add hh₁).differentiable (by simp)),
      action_eq_integral_ω ((hγ.add hh₂).differentiable (by simp)),
      action_eq_integral_ω hγd]
  have hpt : ∀ s ∈ uIcc (0 : ℝ) 1,
      ω (γ s + h₁ s + h₂ s) (deriv (fun x => γ x + h₁ x + h₂ x) s) =
        ω (γ s + h₁ s) (deriv (fun x => γ x + h₁ x) s) +
        ω (γ s + h₂ s) (deriv (fun x => γ x + h₂ x) s) -
        ω (γ s) (deriv γ s) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hd12 : deriv (fun x => γ x + h₁ x + h₂ x) s = deriv γ s + deriv h₁ s + deriv h₂ s :=
      (((hγd s).hasDerivAt.fun_add (h1d s).hasDerivAt).fun_add (h2d s).hasDerivAt).deriv
    have hd1 : deriv (fun x => γ x + h₁ x) s = deriv γ s + deriv h₁ s :=
      ((hγd s).hasDerivAt.fun_add (h1d s).hasDerivAt).deriv
    have hd2 : deriv (fun x => γ x + h₂ x) s = deriv γ s + deriv h₂ s :=
      ((hγd s).hasDerivAt.fun_add (h2d s).hasDerivAt).deriv
    rw [hd12, hd1, hd2]
    rcases hdisj s hs with ⟨h10, hd10⟩ | ⟨h20, hd20⟩
    · simp [h10, hd10]
    · simp [h20, hd20]
  rw [intervalIntegral.integral_congr hpt]
  have hc : ∀ {f : ℝ → V}, ContDiff ℝ (⊤ : ℕ∞) f → IntervalIntegrable (fun s => ω (f s) (deriv f s)) volume 0 1 := by
    intro f hf
    unfold ω
    have hd := hf.continuous_deriv (by simp)
    exact ((((continuous_apply 0).comp hf.continuous).mul ((continuous_apply 2).comp hd)).add
      (((continuous_apply 1).comp hf.continuous).mul ((continuous_apply 3).comp hd))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub ((hc (hγ.add hh₁)).add (hc (hγ.add hh₂))) (hc hγ),
      intervalIntegral.integral_add (hc (hγ.add hh₁)) (hc (hγ.add hh₂))]

/-- Adding up to two small perturbations on disjoint strictly-monotone windows preserves `IsLoop`. -/
lemma isLoop_add_two_helices {γ h₁ h₂ : ℝ → V} (hγ : IsLoop γ)
    (hh₁ : ContDiff ℝ (⊤ : ℕ∞) h₁) (hh₁p : ∀ s, h₁ (s + 1) = h₁ s)
    (hh₂ : ContDiff ℝ (⊤ : ℕ∞) h₂) (hh₂p : ∀ s, h₂ (s + 1) = h₂ s)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < 1)
    (hdisj : Disjoint (Icc a₁ b₁) (Icc a₂ b₂))
    {j₁ j₂ : Fin 4}
    (hmon₁ : ∀ s ∈ Icc a₁ b₁, deriv γ s j₁ ≠ 0)
    (hmon₂ : ∀ s ∈ Icc a₂ b₂, deriv γ s j₂ ≠ 0)
    {ε₁ ε₂ : ℝ}
    (hclr₁ : ∀ s₁ ∈ Icc (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4),
      ∀ s₂ ∈ Ico (0 : ℝ) 1, s₂ ∉ Ioo a₁ b₁ → 2 * ε₁ ≤ ‖γ s₁ - γ s₂‖)
    (hclr₂ : ∀ s₁ ∈ Icc (a₂ + (b₂ - a₂) / 4) (b₂ - (b₂ - a₂) / 4),
      ∀ s₂ ∈ Ico (0 : ℝ) 1, s₂ ∉ Ioo a₂ b₂ → 2 * ε₂ ≤ ‖γ s₁ - γ s₂‖)
    (hsupp₁ : ∀ s ∈ Ico (0 : ℝ) 1, s ∉ Ioo (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4) → h₁ s = 0)
    (hsupp₂ : ∀ s ∈ Ico (0 : ℝ) 1, s ∉ Ioo (a₂ + (b₂ - a₂) / 4) (b₂ - (b₂ - a₂) / 4) → h₂ s = 0)
    (hzero₁ : ∀ s, h₁ s j₁ = 0) (hzero₂ : ∀ s, h₂ s j₂ = 0)
    (hbd₁ : ∀ s, ‖h₁ s‖ < ε₁) (hbd₂ : ∀ s, ‖h₂ s‖ < min ε₁ ε₂) :
    IsLoop (fun s => γ s + h₁ s + h₂ s) := by
  let S₁ := Ioo (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4)
  let S₂ := Ioo (a₂ + (b₂ - a₂) / 4) (b₂ - (b₂ - a₂) / 4)
  let η : ℝ → V := fun s => γ s + h₁ s + h₂ s
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := (hγ.1.add hh₁).add hh₂
  have hη_p : ∀ s, η (s + 1) = η s := fun s => by simp [η, hγ.2.1 s, hh₁p s, hh₂p s]
  have hS₁_sub : S₁ ⊆ Icc (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4) := Ioo_subset_Icc_self
  have hS₂_sub : S₂ ⊆ Icc (a₂ + (b₂ - a₂) / 4) (b₂ - (b₂ - a₂) / 4) := Ioo_subset_Icc_self
  have hIcc₁_sub : Icc (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4) ⊆ Ioo a₁ b₁ := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIcc₂_sub : Icc (a₂ + (b₂ - a₂) / 4) (b₂ - (b₂ - a₂) / 4) ⊆ Ioo a₂ b₂ := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1_zero_on_2 : ∀ s ∈ Icc a₂ b₂, h₁ s = 0 := by
    intro s hs
    apply hsupp₁ s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    intro hm
    exact Set.disjoint_left.mp hdisj (Ioo_subset_Icc_self (hIcc₁_sub (hS₁_sub hm))) hs
  have h2_zero_on_1 : ∀ s ∈ Icc a₁ b₁, h₂ s = 0 := by
    intro s hs
    apply hsupp₂ s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    intro hm
    exact Set.disjoint_right.mp hdisj (Ioo_subset_Icc_self (hIcc₂_sub (hS₂_sub hm))) hs
  have hη_j₁ : ∀ s ∈ Icc a₁ b₁, η s j₁ = γ s j₁ := by
    intro s hs; simp [η, hzero₁ s, h2_zero_on_1 s hs]
  have hη_j₂ : ∀ s ∈ Icc a₂ b₂, η s j₂ = γ s j₂ := by
    intro s hs; simp [η, hzero₂ s, h1_zero_on_2 s hs]
  have hmon_inj : ∀ (a b : ℝ) (j : Fin 4), (∀ s ∈ Icc a b, deriv γ s j ≠ 0) →
      ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, γ s₁ j = γ s₂ j → s₁ = s₂ := by
    intro a b j hmon s₁ hs₁ s₂ hs₂ heq
    by_contra hne
    have hrolle : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc a b → x < y → γ x j = γ y j → False := by
      intro x y hx hy hxy hxyeq
      have hc : ContinuousOn (fun u => γ u j) (Icc x y) :=
        ((continuous_apply j).comp hγ.1.continuous).continuousOn
      obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_zero hxy hc hxyeq
      have hξ_ab : ξ ∈ Icc a b := ⟨by linarith [hx.1, hξ_mem.1], by linarith [hy.2, hξ_mem.2]⟩
      rw [deriv_coord (hγ.1.differentiable (by simp)) j ξ] at hξ
      exact hmon ξ hξ_ab hξ
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hrolle s₁ s₂ hs₁ hs₂ hlt heq
    · exact hrolle s₂ s₁ hs₂ hs₁ hgt heq.symm
  refine ⟨hη_cd, hη_p, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    change η s₁ = η s₂ at heq
    by_cases h1in : s₁ ∈ S₁
    · by_cases h2ab : s₂ ∈ Ioo a₁ b₁
      · have hs1_ab : s₁ ∈ Icc a₁ b₁ := Ioo_subset_Icc_self (hIcc₁_sub (hS₁_sub h1in))
        have hs2_ab : s₂ ∈ Icc a₁ b₁ := Ioo_subset_Icc_self h2ab
        have hj : γ s₁ j₁ = γ s₂ j₁ := by
          have := congr_fun heq j₁
          rwa [hη_j₁ s₁ hs1_ab, hη_j₁ s₂ hs2_ab] at this
        exact hmon_inj a₁ b₁ j₁ hmon₁ s₁ hs1_ab s₂ hs2_ab hj
      · exfalso
        have hclr := hclr₁ s₁ (hS₁_sub h1in) s₂ hs₂ h2ab
        have hdiff : γ s₁ - γ s₂ = (h₁ s₂ + h₂ s₂) - (h₁ s₁ + h₂ s₁) := by
          ext i; have := congr_fun heq i; simp [η] at this ⊢; linarith
        have h21 : h₂ s₁ = 0 := h2_zero_on_1 s₁ (Ioo_subset_Icc_self (hIcc₁_sub (hS₁_sub h1in)))
        have h12 : h₁ s₂ = 0 := hsupp₁ s₂ hs₂ (fun hm => h2ab (hIcc₁_sub (hS₁_sub hm)))
        rw [h21, h12, zero_add, add_zero] at hdiff
        have hnorm : ‖γ s₁ - γ s₂‖ ≤ ‖h₂ s₂‖ + ‖h₁ s₁‖ := by
          rw [hdiff]; exact norm_sub_le (h₂ s₂) (h₁ s₁)
        have hb1 : ‖h₁ s₁‖ < ε₁ := hbd₁ s₁
        have hb2 : ‖h₂ s₂‖ < ε₁ := lt_of_lt_of_le (hbd₂ s₂) (min_le_left _ _)
        linarith
    · by_cases h2in : s₂ ∈ S₁
      · by_cases h1ab : s₁ ∈ Ioo a₁ b₁
        · have hs1_ab : s₁ ∈ Icc a₁ b₁ := Ioo_subset_Icc_self h1ab
          have hs2_ab : s₂ ∈ Icc a₁ b₁ := Ioo_subset_Icc_self (hIcc₁_sub (hS₁_sub h2in))
          have hj : γ s₁ j₁ = γ s₂ j₁ := by
            have := congr_fun heq j₁
            rwa [hη_j₁ s₁ hs1_ab, hη_j₁ s₂ hs2_ab] at this
          exact hmon_inj a₁ b₁ j₁ hmon₁ s₁ hs1_ab s₂ hs2_ab hj
        · exfalso
          have hclr := hclr₁ s₂ (hS₁_sub h2in) s₁ hs₁ h1ab
          have hdiff : γ s₂ - γ s₁ = (h₁ s₁ + h₂ s₁) - (h₁ s₂ + h₂ s₂) := by
            ext i; have := congr_fun heq i; simp [η] at this ⊢; linarith
          have h22 : h₂ s₂ = 0 := h2_zero_on_1 s₂ (Ioo_subset_Icc_self (hIcc₁_sub (hS₁_sub h2in)))
          have h11 : h₁ s₁ = 0 := hsupp₁ s₁ hs₁ (fun hm => h1ab (hIcc₁_sub (hS₁_sub hm)))
          rw [h22, h11, zero_add, add_zero] at hdiff
          have hnorm : ‖γ s₂ - γ s₁‖ ≤ ‖h₂ s₁‖ + ‖h₁ s₂‖ := by
            rw [hdiff]; exact norm_sub_le (h₂ s₁) (h₁ s₂)
          have hb1 : ‖h₁ s₂‖ < ε₁ := hbd₁ s₂
          have hb2 : ‖h₂ s₁‖ < ε₁ := lt_of_lt_of_le (hbd₂ s₁) (min_le_left _ _)
          linarith
      · have h11 : h₁ s₁ = 0 := hsupp₁ s₁ hs₁ h1in
        have h12 : h₁ s₂ = 0 := hsupp₁ s₂ hs₂ h2in
        by_cases h1in2 : s₁ ∈ S₂
        · by_cases h2ab : s₂ ∈ Ioo a₂ b₂
          · have hs1_ab : s₁ ∈ Icc a₂ b₂ := Ioo_subset_Icc_self (hIcc₂_sub (hS₂_sub h1in2))
            have hs2_ab : s₂ ∈ Icc a₂ b₂ := Ioo_subset_Icc_self h2ab
            have hj : γ s₁ j₂ = γ s₂ j₂ := by
              have := congr_fun heq j₂
              rwa [hη_j₂ s₁ hs1_ab, hη_j₂ s₂ hs2_ab] at this
            exact hmon_inj a₂ b₂ j₂ hmon₂ s₁ hs1_ab s₂ hs2_ab hj
          · exfalso
            have hclr := hclr₂ s₁ (hS₂_sub h1in2) s₂ hs₂ h2ab
            have h22 : h₂ s₂ = 0 := hsupp₂ s₂ hs₂ (fun hm => h2ab (hIcc₂_sub (hS₂_sub hm)))
            have hdiff : γ s₁ - γ s₂ = -h₂ s₁ := by
              ext i; have := congr_fun heq i; simp [η, h11, h12, h22] at this ⊢; linarith
            have hnorm : ‖γ s₁ - γ s₂‖ = ‖h₂ s₁‖ := by rw [hdiff, norm_neg]
            have hb2 : ‖h₂ s₁‖ < ε₂ := lt_of_lt_of_le (hbd₂ s₁) (min_le_right _ _)
            have hε2_nn : 0 ≤ ε₂ := le_of_lt (lt_of_le_of_lt (norm_nonneg _) hb2)
            linarith
        · by_cases h2in2 : s₂ ∈ S₂
          · by_cases h1ab : s₁ ∈ Ioo a₂ b₂
            · have hs1_ab : s₁ ∈ Icc a₂ b₂ := Ioo_subset_Icc_self h1ab
              have hs2_ab : s₂ ∈ Icc a₂ b₂ := Ioo_subset_Icc_self (hIcc₂_sub (hS₂_sub h2in2))
              have hj : γ s₁ j₂ = γ s₂ j₂ := by
                have := congr_fun heq j₂
                rwa [hη_j₂ s₁ hs1_ab, hη_j₂ s₂ hs2_ab] at this
              exact hmon_inj a₂ b₂ j₂ hmon₂ s₁ hs1_ab s₂ hs2_ab hj
            · exfalso
              have hclr := hclr₂ s₂ (hS₂_sub h2in2) s₁ hs₁ h1ab
              have h21 : h₂ s₁ = 0 := hsupp₂ s₁ hs₁ (fun hm => h1ab (hIcc₂_sub (hS₂_sub hm)))
              have hdiff : γ s₂ - γ s₁ = -h₂ s₂ := by
                ext i; have := congr_fun heq i; simp [η, h11, h12, h21] at this ⊢; linarith
              have hnorm : ‖γ s₂ - γ s₁‖ = ‖h₂ s₂‖ := by rw [hdiff, norm_neg]
              have hb2 : ‖h₂ s₂‖ < ε₂ := lt_of_lt_of_le (hbd₂ s₂) (min_le_right _ _)
              have hε2_nn : 0 ≤ ε₂ := le_of_lt (lt_of_le_of_lt (norm_nonneg _) hb2)
              linarith
          · have h21 : h₂ s₁ = 0 := hsupp₂ s₁ hs₁ h1in2
            have h22 : h₂ s₂ = 0 := hsupp₂ s₂ hs₂ h2in2
            have hγeq : γ s₁ = γ s₂ := by
              ext i; have := congr_fun heq i; simp [η, h11, h12, h21, h22] at this; exact this
            exact hγ.2.2.1 s₁ hs₁ s₂ hs₂ hγeq
  · intro s h0
    -- Reduce to `s' = s - ⌊s⌋ ∈ Ico 0 1` by periodicity.
    have hper_deriv : ∀ (f : ℝ → V), (∀ x, f (x + 1) = f x) → deriv f (s - ⌊s⌋) = deriv f s := by
      intro f hfp
      have hf_int : ∀ (k : ℤ) (x : ℝ), f (x + k) = f x := by
        intro k; induction k using Int.induction_on with
        | zero => intro x; simp
        | succ n ih =>
          intro x; rw [show x + ((n : ℤ) + 1 : ℤ) = (x + (n : ℤ)) + 1 by push_cast; ring, hfp, ih]
        | pred n ih =>
          intro x
          have := hfp (x + (-(n : ℤ) - 1 : ℤ))
          rw [show x + (-(n : ℤ) - 1 : ℤ) + 1 = x + (-(n : ℤ) : ℤ) by push_cast; ring] at this
          rw [← this, ih]
      have hfun : (fun x => f (x + ((-⌊s⌋ : ℤ) : ℝ))) = f := funext (fun x => hf_int (-⌊s⌋) x)
      have := congr_arg (fun g => deriv g s) hfun
      simpa [deriv_comp_add_const, sub_eq_add_neg] using this
    let s' := s - ⌊s⌋
    have hs' : s' ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
    have h0' : deriv η s' = 0 := by rw [hper_deriv η hη_p]; exact h0
    have hηd := hη_cd.differentiable (by simp)
    have hγd := hγ.1.differentiable (by simp)
    have hh1d := hh₁.differentiable (by simp)
    have hh2d := hh₂.differentiable (by simp)
    have hderiv_sum : deriv η s' = deriv γ s' + deriv h₁ s' + deriv h₂ s' :=
      (((hγd s').hasDerivAt.fun_add (hh1d s').hasDerivAt).fun_add (hh2d s').hasDerivAt).deriv
    by_cases h1ab : s' ∈ Ioo a₁ b₁
    · have h2ev : h₂ =ᶠ[𝓝 s'] fun _ => 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds h1ab] with x hx
        exact h2_zero_on_1 x (Ioo_subset_Icc_self hx)
      have hd2 : deriv h₂ s' = 0 := by rw [h2ev.deriv_eq, deriv_const]
      have hd1j : deriv h₁ s' j₁ = 0 := by
        rw [← deriv_coord hh1d j₁ s']
        have : (fun x => h₁ x j₁) = fun _ => 0 := funext hzero₁
        rw [this, deriv_const]
      have hcoord := congr_fun h0' j₁
      rw [hderiv_sum, hd2] at hcoord
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, hd1j] at hcoord
      exact hmon₁ s' (Ioo_subset_Icc_self h1ab) hcoord
    · by_cases h2ab : s' ∈ Ioo a₂ b₂
      · have h1ev : h₁ =ᶠ[𝓝 s'] fun _ => 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds h2ab] with x hx
          exact h1_zero_on_2 x (Ioo_subset_Icc_self hx)
        have hd1 : deriv h₁ s' = 0 := by rw [h1ev.deriv_eq, deriv_const]
        have hd2j : deriv h₂ s' j₂ = 0 := by
          rw [← deriv_coord hh2d j₂ s']
          have : (fun x => h₂ x j₂) = fun _ => 0 := funext hzero₂
          rw [this, deriv_const]
        have hcoord := congr_fun h0' j₂
        rw [hderiv_sum, hd1] at hcoord
        simp only [Pi.add_apply, Pi.zero_apply, add_zero, hd2j] at hcoord
        exact hmon₂ s' (Ioo_subset_Icc_self h2ab) hcoord
      · -- Outside both `(a₁, b₁)` and `(a₂, b₂)`, both `h₁` and `h₂` vanish on a neighborhood of `s'`.
        have hzero_nhds : ∀ (h : ℝ → V), (∀ x, h (x + 1) = h x) →
            ∀ (a b : ℝ), 0 < a → a < b → b < 1 →
            (∀ x ∈ Ico (0 : ℝ) 1, x ∉ Ioo (a + (b - a) / 4) (b - (b - a) / 4) → h x = 0) →
            s' ∉ Ioo a b → h =ᶠ[𝓝 s'] fun _ => 0 := by
          intro h hp a b ha hab hb hsupp hnot
          have hr : 0 < (b - a) / 4 := by linarith
          by_cases hlt : s' ≤ a
          · have hU : IsOpen (Ioo (-(1 - b)) (a + (b - a) / 4)) := isOpen_Ioo
            have hmem : s' ∈ Ioo (-(1 - b)) (a + (b - a) / 4) := ⟨by linarith [hs'.1], by linarith⟩
            filter_upwards [hU.mem_nhds hmem] with x hx
            by_cases hx0 : 0 ≤ x
            · exact hsupp x ⟨hx0, by linarith [hx.2]⟩ (fun hm => by linarith [hm.1, hx.2])
            · rw [← hp x]
              exact hsupp (x + 1) ⟨by linarith [hx.1], by linarith⟩ (fun hm => by linarith [hm.2, hx.1])
          · have hge : b ≤ s' := by
              have hlt' : a < s' := lt_of_not_ge hlt
              by_contra hlt2; exact hnot ⟨hlt', lt_of_not_ge hlt2⟩
            have hU : IsOpen (Ioo (b - (b - a) / 4) (1 + a)) := isOpen_Ioo
            have hmem : s' ∈ Ioo (b - (b - a) / 4) (1 + a) := ⟨by linarith, by linarith [hs'.2]⟩
            filter_upwards [hU.mem_nhds hmem] with x hx
            by_cases hx1 : x < 1
            · exact hsupp x ⟨by linarith [hx.1], hx1⟩ (fun hm => by linarith [hm.2, hx.1])
            · have hle1 : 1 ≤ x := le_of_not_gt hx1
              have hx' : x - 1 + 1 = x := by ring
              rw [← hx', hp (x - 1)]
              exact hsupp (x - 1) ⟨by linarith, by linarith [hx.2]⟩ (fun hm => by linarith [hm.1, hx.2])
        have hd1 : deriv h₁ s' = 0 := by
          rw [(hzero_nhds h₁ hh₁p a₁ b₁ ha₁ hab₁ hb₁ hsupp₁ h1ab).deriv_eq, deriv_const]
        have hd2 : deriv h₂ s' = 0 := by
          rw [(hzero_nhds h₂ hh₂p a₂ b₂ ha₂ hab₂ hb₂ hsupp₂ h2ab).deriv_eq, deriv_const]
        rw [hderiv_sum, hd1, hd2, add_zero, add_zero] at h0'
        exact hγ.2.2.2 s' h0'

/-! ### Section 6c: Local clearance, helix handoff & slide, and main theorem -/

lemma exists_clearance {Γ : ℝ → ℝ → V}
    (hΓ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ p.1 p.2))
    {t₀ t₁ : ℝ} (ht01 : t₀ ≤ t₁) (hloop : ∀ t ∈ Icc t₀ t₁, IsLoop (Γ t))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ ε > 0, ∀ t ∈ Icc t₀ t₁,
      ∀ s₁ ∈ Icc (a + (b - a) / 4) (b - (b - a) / 4),
      ∀ s₂ ∈ Ico (0 : ℝ) 1, s₂ ∉ Ioo a b → 2 * ε ≤ ‖Γ t s₁ - Γ t s₂‖ := by
  let K₁ : Set ℝ := Icc (a + (b - a) / 4) (b - (b - a) / 4)
  let K₂ : Set ℝ := Icc (0 : ℝ) a ∪ Icc b 1
  let K : Set (ℝ × ℝ × ℝ) := Icc t₀ t₁ ×ˢ (K₁ ×ˢ K₂)
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc))
  have hK_ne : K.Nonempty :=
    ⟨(t₀, (a + b) / 2, 0), ⟨le_rfl, ht01⟩, ⟨by linarith, by linarith⟩, Or.inl ⟨le_rfl, ha.le⟩⟩
  let F : ℝ × ℝ × ℝ → ℝ := fun p => ‖Γ p.1 p.2.1 - Γ p.1 p.2.2‖
  have hF_cont : Continuous F :=
    ((hΓ.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
      (hΓ.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).norm
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hF_cont.continuousOn
  have hm_pos : 0 < F p₀ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    intro heq
    have hlt := hloop p₀.1 hp₀_mem.1
    have hs1_ico : p₀.2.1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hp₀_mem.2.1.1], by linarith [hp₀_mem.2.1.2]⟩
    by_cases hs2_lt1 : p₀.2.2 < 1
    · have hs2_ico : p₀.2.2 ∈ Ico (0 : ℝ) 1 := by
        rcases hp₀_mem.2.2 with h | h
        · exact ⟨h.1, hs2_lt1⟩
        · exact ⟨by linarith [h.1], hs2_lt1⟩
      have hseq := hlt.2.2.1 p₀.2.1 hs1_ico p₀.2.2 hs2_ico heq
      rcases hp₀_mem.2.2 with h | h
      · linarith [hp₀_mem.2.1.1, h.2]
      · linarith [hp₀_mem.2.1.2, h.1]
    · have hs2_eq1 : p₀.2.2 = 1 := by
        rcases hp₀_mem.2.2 with h | h
        · linarith [h.2]
        · exact le_antisymm h.2 (le_of_not_gt hs2_lt1)
      have h01 : Γ p₀.1 1 = Γ p₀.1 0 := by simpa using hlt.2.1 0
      rw [hs2_eq1, h01] at heq
      have hseq := hlt.2.2.1 p₀.2.1 hs1_ico 0 ⟨le_rfl, zero_lt_one⟩ heq
      linarith [hp₀_mem.2.1.1]
  refine ⟨F p₀ / 2, half_pos hm_pos, fun t ht s₁ hs₁ s₂ hs₂ hnot => ?_⟩
  have hs2_K2 : s₂ ∈ K₂ := by
    simp only [Set.mem_Ioo, not_and, not_lt] at hnot
    by_cases h : s₂ ≤ a
    · exact Or.inl ⟨hs₂.1, h⟩
    · exact Or.inr ⟨hnot (lt_of_not_ge h), hs₂.2.le⟩
  have hle : F p₀ ≤ F (t, s₁, s₂) := hp₀_min ⟨ht, hs₁, hs2_K2⟩
  linarith

lemma exists_phase_C2_zero {γ : ℝ → V} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (j : Fin 4) (N : ℕ) :
    ∃ c d : ℝ, c ^ 2 + d ^ 2 = 1 ∧
      ∫ s in (0 : ℝ)..1, (χ s * phiNPerp N c d s) * Ω (Pi.single (compPair j).2 1) (deriv γ s) = 0 := by
  let eq : V := Pi.single (compPair j).2 1
  have hΩ_cont : Continuous (fun s => Ω eq (deriv γ s)) := by
    unfold Ω ω
    have hd := hγ.continuous_deriv (by simp)
    exact ((continuous_const.mul ((continuous_apply 2).comp hd)).add
      (continuous_const.mul ((continuous_apply 3).comp hd))).sub
      ((((continuous_apply 0).comp hd).mul continuous_const).add
        (((continuous_apply 1).comp hd).mul continuous_const))
  let Ic : ℝ := ∫ s in (0 : ℝ)..1, (χ s * Real.cos (2 * π * (N : ℝ) * s)) * Ω eq (deriv γ s)
  let Is : ℝ := ∫ s in (0 : ℝ)..1, (χ s * Real.sin (2 * π * (N : ℝ) * s)) * Ω eq (deriv γ s)
  have hsplit : ∀ c d : ℝ,
      ∫ s in (0 : ℝ)..1, (χ s * phiNPerp N c d s) * Ω eq (deriv γ s) = -d * Ic + c * Is := by
    intro c d
    have hpt : ∀ s, (χ s * phiNPerp N c d s) * Ω eq (deriv γ s) =
        (-d) * ((χ s * Real.cos (2 * π * (N : ℝ) * s)) * Ω eq (deriv γ s)) +
        c * ((χ s * Real.sin (2 * π * (N : ℝ) * s)) * Ω eq (deriv γ s)) := by
      intro s; unfold phiNPerp; ring
    simp_rw [hpt]
    have hc1 : IntervalIntegrable (fun s => (-d) * ((χ s * Real.cos (2 * π * (N : ℝ) * s)) * Ω eq (deriv γ s))) volume 0 1 :=
      (continuous_const.mul ((hχ.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hΩ_cont)).intervalIntegrable 0 1
    have hc2 : IntervalIntegrable (fun s => c * ((χ s * Real.sin (2 * π * (N : ℝ) * s)) * Ω eq (deriv γ s))) volume 0 1 :=
      (continuous_const.mul ((hχ.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul hΩ_cont)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  by_cases h0 : Ic = 0 ∧ Is = 0
  · refine ⟨1, 0, by norm_num, ?_⟩
    rw [hsplit, h0.1, h0.2]; ring
  · have hpos : 0 < Ic ^ 2 + Is ^ 2 := by
      rcases not_and_or.mp h0 with h1 | h2
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg Is]
      · linarith [sq_nonneg Ic, sq_pos_of_ne_zero h2]
    let r := Real.sqrt (Ic ^ 2 + Is ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    refine ⟨Ic / r, Is / r, ?_, ?_⟩
    · have hsq : r ^ 2 = Ic ^ 2 + Is ^ 2 := Real.sq_sqrt hpos.le
      calc (Ic / r) ^ 2 + (Is / r) ^ 2 = (Ic ^ 2 + Is ^ 2) / r ^ 2 := by ring
        _ = r ^ 2 / r ^ 2 := by rw [hsq]
        _ = 1 := div_self (pow_ne_zero 2 hr.ne')
    · rw [hsplit]; ring

lemma norm_compPair_comb_le (j : Fin 4) (a b : ℝ) :
    ‖a • (Pi.single (compPair j).1 (1 : ℝ) : V) + b • (Pi.single (compPair j).2 (1 : ℝ) : V)‖ ≤ max |a| |b| := by
  rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg a) (le_max_left _ _))]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases j <;> fin_cases i <;> simp [compPair]

lemma disjoint_deriv_zero_of_supp {h₁ h₂ : ℝ → V}
    (hh₁p : ∀ s, h₁ (s + 1) = h₁ s) (hh₂p : ∀ s, h₂ (s + 1) = h₂ s)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < 1)
    (hdisj : Disjoint (Icc a₁ b₁) (Icc a₂ b₂))
    (hsupp₁ : ∀ s ∈ Ico (0 : ℝ) 1, s ∉ Ioo (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4) → h₁ s = 0)
    (hsupp₂ : ∀ s ∈ Ico (0 : ℝ) 1, s ∉ Ioo (a₂ + (b₂ - a₂) / 4) (b₂ - (b₂ - a₂) / 4) → h₂ s = 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, (h₁ s = 0 ∧ deriv h₁ s = 0) ∨ (h₂ s = 0 ∧ deriv h₂ s = 0) := by
  intro s hs
  by_cases h1ab : s ∈ Ioo a₁ b₁
  · right
    have hev : h₂ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds h1ab] with x hx
      apply hsupp₂ x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      intro hm
      exact Set.disjoint_left.mp hdisj (Ioo_subset_Icc_self hx)
        ⟨by linarith [hm.1], by linarith [hm.2]⟩
    exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩
  · left
    have hev : h₁ =ᶠ[𝓝 s] fun _ => 0 := by
      by_cases hle : s ≤ a₁
      · have hU : IsOpen (Ioo (-(1 - b₁)) (a₁ + (b₁ - a₁) / 4)) := isOpen_Ioo
        have hmem : s ∈ Ioo (-(1 - b₁)) (a₁ + (b₁ - a₁) / 4) := ⟨by linarith [hs.1], by linarith⟩
        filter_upwards [hU.mem_nhds hmem] with x hx
        by_cases hx0 : 0 ≤ x
        · exact hsupp₁ x ⟨hx0, by linarith [hx.2]⟩ (fun hm => by linarith [hm.1, hx.2])
        · rw [← hh₁p x]
          exact hsupp₁ (x + 1) ⟨by linarith [hx.1], by linarith⟩ (fun hm => by linarith [hm.2, hx.1])
      · have hge : b₁ ≤ s := by
          have hlt' : a₁ < s := lt_of_not_ge hle
          by_contra hlt2; exact h1ab ⟨hlt', lt_of_not_ge hlt2⟩
        have hU : IsOpen (Ioo (b₁ - (b₁ - a₁) / 4) (1 + a₁)) := isOpen_Ioo
        have hmem : s ∈ Ioo (b₁ - (b₁ - a₁) / 4) (1 + a₁) := ⟨by linarith, by linarith [hs.2]⟩
        filter_upwards [hU.mem_nhds hmem] with x hx
        by_cases hx1 : x < 1
        · exact hsupp₁ x ⟨by linarith [hx.1], hx1⟩ (fun hm => by linarith [hm.2, hx.1])
        · have hle1 : 1 ≤ x := le_of_not_gt hx1
          have hx' : x - 1 + 1 = x := by ring
          rw [← hx', hh₁p (x - 1)]
          exact hsupp₁ (x - 1) ⟨by linarith, by linarith [hx.2]⟩ (fun hm => by linarith [hm.1, hx.2])
    exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩

/-- L-shaped action-preserving isotopy turning ON a high-frequency helix on window 2 while `γ + h₁` is fixed. -/
lemma isotopic_helix_turn_on {γ h₁ : ℝ → V} (hγ : IsLoop γ)
    (hh₁ : ContDiff ℝ (⊤ : ℕ∞) h₁) (hh₁p : ∀ s, h₁ (s + 1) = h₁ s)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < 1)
    (hdisj : Disjoint (Icc a₁ b₁) (Icc a₂ b₂))
    {j₁ j₂ : Fin 4}
    (hmon₁ : ∀ s ∈ Icc a₁ b₁, deriv γ s j₁ ≠ 0)
    (hmon₂ : ∀ s ∈ Icc a₂ b₂, deriv γ s j₂ ≠ 0)
    {ε₁ ε₂ : ℝ}
    (hclr₁ : ∀ s₁ ∈ Icc (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4),
      ∀ s₂ ∈ Ico (0 : ℝ) 1, s₂ ∉ Ioo a₁ b₁ → 2 * ε₁ ≤ ‖γ s₁ - γ s₂‖)
    (hclr₂ : ∀ s₁ ∈ Icc (a₂ + (b₂ - a₂) / 4) (b₂ - (b₂ - a₂) / 4),
      ∀ s₂ ∈ Ico (0 : ℝ) 1, s₂ ∉ Ioo a₂ b₂ → 2 * ε₂ ≤ ‖γ s₁ - γ s₂‖)
    (hsupp₁ : ∀ s ∈ Ico (0 : ℝ) 1, s ∉ Ioo (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4) → h₁ s = 0)
    (hzero₁ : ∀ s, h₁ s j₁ = 0) (hbd₁ : ∀ s, ‖h₁ s‖ < ε₁)
    {N : ℕ} {c d r₀ : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < min ε₁ ε₂)
    (hC2 : ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiNPerp N c d s) * Ω (Pi.single (compPair j₂).2 1) (deriv γ s) = 0)
    (hAN_ne : (- ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiNPerp N c d s) *
      deriv (fun x => bump a₂ b₂ x * phiN N c d x) s) ≠ 0)
    (hv₀_lt : |-(∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiN N c d s) * Ω (Pi.single (compPair j₂).1 1) (deriv γ s)) /
      (- ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiNPerp N c d s) *
        deriv (fun x => bump a₂ b₂ x * phiN N c d x) s)| < r₀) :
    let ep : V := Pi.single (compPair j₂).1 1
    let eq : V := Pi.single (compPair j₂).2 1
    let f : ℝ → ℝ := fun s => bump a₂ b₂ s * phiN N c d s
    let g : ℝ → ℝ := fun s => bump a₂ b₂ s * phiNPerp N c d s
    let C1 : ℝ := ∫ s in (0 : ℝ)..1, f s * Ω ep (deriv γ s)
    let AN : ℝ := - ∫ s in (0 : ℝ)..1, g s * deriv f s
    let v₀ : ℝ := -C1 / AN
    Isotopic (fun s => γ s + h₁ s) (fun s => γ s + h₁ s + ((r₀ * f s) • ep + (v₀ * g s) • eq)) := by
  intro ep eq f g C1 AN v₀
  have hχ_cd := bump_contDiff ha₂ hab₂ hb₂
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := hχ_cd.mul (phiN_contDiff N c d)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hχ_cd.mul (phiNPerp_contDiff N c d)
  have hf_p : ∀ s, f (s + 1) = f s := fun s => by simp [f, bump_periodic, phiN_periodic]
  have hg_p : ∀ s, g (s + 1) = g s := fun s => by simp [g, bump_periodic, phiNPerp_periodic]
  have hmk_loop : ∀ u v : ℝ, |u| ≤ r₀ → |v| < r₀ →
      IsLoop (fun s => γ s + h₁ s + ((u * f s) • ep + (v * g s) • eq)) := by
    intro u v hu hv
    refine isLoop_add_two_helices hγ hh₁ hh₁p
      (((contDiff_const.mul hf_cd).smul contDiff_const).add ((contDiff_const.mul hg_cd).smul contDiff_const))
      (fun s => by simp [hf_p s, hg_p s])
      ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj hmon₁ hmon₂ hclr₁ hclr₂ hsupp₁
      (fun s hs hnot => by
        have hb0 : bump a₂ b₂ s = 0 := bump_eq_zero_of_not_Ioo hab₂ hs hnot
        simp [f, g, hb0])
      hzero₁
      (fun s => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ep, eq]
        rw [Pi.single_eq_of_ne (compPair_ne_fst j₂).symm, Pi.single_eq_of_ne (compPair_ne_snd j₂).symm]
        simp)
      hbd₁
      (fun s => by
        have hle := norm_compPair_comb_le j₂ (u * f s) (v * g s)
        have hfb : |f s| ≤ 1 := by
          rw [show f s = bump a₂ b₂ s * phiN N c d s from rfl, abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
          have h1 := bump_le_one a₂ b₂ s
          have h2 := abs_phiN_le hcd N s
          nlinarith [bump_nonneg a₂ b₂ s, abs_nonneg (phiN N c d s)]
        have hgb : |g s| ≤ 1 := by
          rw [show g s = bump a₂ b₂ s * phiNPerp N c d s from rfl, abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
          have h1 := bump_le_one a₂ b₂ s
          have h2 := abs_phiNPerp_le hcd N s
          nlinarith [bump_nonneg a₂ b₂ s, abs_nonneg (phiNPerp N c d s)]
        have huf : |u * f s| ≤ r₀ := by
          rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg (f s)]
        have hvg : |v * g s| ≤ r₀ := by
          rw [abs_mul]; nlinarith [abs_nonneg v, abs_nonneg (g s)]
        exact lt_of_le_of_lt (hle.trans (max_le huf hvg)) hr₀_lt)
  have hmk_act : ∀ u v : ℝ,
      action (fun s => γ s + h₁ s + ((u * f s) • ep + (v * g s) • eq)) =
        action (fun s => γ s + h₁ s) + u * C1 + (u * v) * AN := by
    intro u v
    have hh2_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s => (u * f s) • ep + (v * g s) • eq) :=
      ((contDiff_const.mul hf_cd).smul contDiff_const).add ((contDiff_const.mul hg_cd).smul contDiff_const)
    have hdj := disjoint_deriv_zero_of_supp (h₁ := h₁) (h₂ := fun s => (u * f s) • ep + (v * g s) • eq)
      hh₁p (fun s => by simp [hf_p s, hg_p s])
      ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj hsupp₁
      (fun s hs hnot => by simp [f, g, bump_eq_zero_of_not_Ioo hab₂ hs hnot])
    rw [action_add_disjoint hγ.1 hh₁ hh2_cd hdj]
    have hha := helix_action_formula hγ.1 hγ.2.1 hχ_cd (bump_periodic a₂ b₂) j₂ N c d u v
    have hfun : (fun s => γ s + ((u * f s) • ep + (v * g s) • eq)) =
        fun s => γ s + (u * f s) • ep + (v * g s) • eq := by ext s i; simp; ring
    rw [hfun, hha, hC2]
    ring
  have hv₀_lt' : |v₀| < r₀ := hv₀_lt
  have hleg1 : Isotopic (fun s => γ s + h₁ s) (fun s => γ s + h₁ s + ((0 * f s) • ep + (v₀ * g s) • eq)) := by
    refine ⟨fun t s => γ s + h₁ s + (((0 : ℝ) * f s) • ep + ((t * v₀) * g s) • eq), ?_, ?_, ?_, ?_⟩
    · exact ((hγ.1.comp contDiff_snd).add (hh₁.comp contDiff_snd)).add
        (((contDiff_const.mul (hf_cd.comp contDiff_snd)).smul contDiff_const).add
          (((contDiff_fst.mul contDiff_const).mul (hg_cd.comp contDiff_snd)).smul contDiff_const))
    · ext s i; simp
    · ext s i; simp
    · intro t ht
      refine ⟨hmk_loop 0 (t * v₀) (by simp [hr₀_pos.le]) ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg ht.1]
        have : t * |v₀| ≤ 1 * |v₀| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        linarith [hv₀_lt']
      · rw [hmk_act 0 (t * v₀)]; ring
  have hleg2 : Isotopic (fun s => γ s + h₁ s + ((0 * f s) • ep + (v₀ * g s) • eq))
      (fun s => γ s + h₁ s + ((r₀ * f s) • ep + (v₀ * g s) • eq)) := by
    refine ⟨fun t s => γ s + h₁ s + (((t * r₀) * f s) • ep + (v₀ * g s) • eq), ?_, ?_, ?_, ?_⟩
    · exact ((hγ.1.comp contDiff_snd).add (hh₁.comp contDiff_snd)).add
        ((((contDiff_fst.mul contDiff_const).mul (hf_cd.comp contDiff_snd)).smul contDiff_const).add
          ((contDiff_const.mul (hg_cd.comp contDiff_snd)).smul contDiff_const))
    · ext s i; simp
    · ext s i; simp
    · intro t ht
      refine ⟨hmk_loop (t * r₀) v₀ ?_ hv₀_lt', ?_⟩
      · rw [abs_mul, abs_of_nonneg ht.1, abs_of_pos hr₀_pos]
        nlinarith [ht.2]
      · rw [hmk_act (t * r₀) v₀, hmk_act 0 v₀]
        have hcancel : C1 + v₀ * AN = 0 := by
          dsimp only [v₀]; rw [div_mul_cancel₀ _ hAN_ne]; ring
        linear_combination t * r₀ * hcancel
  exact hleg1.trans hleg2

lemma helix_norm_lt {a b c d r₀ u v ε : ℝ} {j : Fin 4} {N : ℕ}
    (hcd : c ^ 2 + d ^ 2 = 1) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < ε)
    (hu : |u| ≤ r₀) (hv : |v| < r₀) (s : ℝ) :
    ‖(u * (bump a b s * phiN N c d s)) • (Pi.single (compPair j).1 (1 : ℝ) : V) +
      (v * (bump a b s * phiNPerp N c d s)) • (Pi.single (compPair j).2 (1 : ℝ) : V)‖ < ε := by
  have hle := norm_compPair_comb_le j (u * (bump a b s * phiN N c d s)) (v * (bump a b s * phiNPerp N c d s))
  have hfb : |bump a b s * phiN N c d s| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
    have := bump_le_one a b s; have := abs_phiN_le hcd N s
    nlinarith [bump_nonneg a b s, abs_nonneg (phiN N c d s)]
  have hgb : |bump a b s * phiNPerp N c d s| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
    have := bump_le_one a b s; have := abs_phiNPerp_le hcd N s
    nlinarith [bump_nonneg a b s, abs_nonneg (phiNPerp N c d s)]
  have huf : |u * (bump a b s * phiN N c d s)| ≤ r₀ := by
    rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg (bump a b s * phiN N c d s)]
  have hvg : |v * (bump a b s * phiNPerp N c d s)| ≤ r₀ := by
    rw [abs_mul]; nlinarith [abs_nonneg v, abs_nonneg (bump a b s * phiNPerp N c d s)]
  exact lt_of_le_of_lt (hle.trans (max_le huf hvg)) hr₀_lt

/-- Substep C: fade out `h₁` linearly at fixed `γ` while keeping action `A` via `v₁(τ)`. -/
lemma isotopic_helix_fade {γ h₁ : ℝ → V} (hγ : IsLoop γ)
    (hh₁ : ContDiff ℝ (⊤ : ℕ∞) h₁) (hh₁p : ∀ s, h₁ (s + 1) = h₁ s)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < 1)
    (hdisj : Disjoint (Icc a₁ b₁) (Icc a₂ b₂))
    {j₁ j₂ : Fin 4}
    (hmon₁ : ∀ s ∈ Icc a₁ b₁, deriv γ s j₁ ≠ 0)
    (hmon₂ : ∀ s ∈ Icc a₂ b₂, deriv γ s j₂ ≠ 0)
    {ε₁ ε₂ : ℝ}
    (hclr₁ : ∀ s₁ ∈ Icc (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4),
      ∀ s₂ ∈ Ico (0 : ℝ) 1, s₂ ∉ Ioo a₁ b₁ → 2 * ε₁ ≤ ‖γ s₁ - γ s₂‖)
    (hclr₂ : ∀ s₁ ∈ Icc (a₂ + (b₂ - a₂) / 4) (b₂ - (b₂ - a₂) / 4),
      ∀ s₂ ∈ Ico (0 : ℝ) 1, s₂ ∉ Ioo a₂ b₂ → 2 * ε₂ ≤ ‖γ s₁ - γ s₂‖)
    (hsupp₁ : ∀ s ∈ Ico (0 : ℝ) 1, s ∉ Ioo (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4) → h₁ s = 0)
    (hzero₁ : ∀ s, h₁ s j₁ = 0) (hbd₁ : ∀ s, ‖h₁ s‖ < ε₁)
    {N : ℕ} {c d r₀ A : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < min ε₁ ε₂)
    (hC2 : ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiNPerp N c d s) * Ω (Pi.single (compPair j₂).2 1) (deriv γ s) = 0)
    (hAN_pos : 0 < - ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiNPerp N c d s) *
      deriv (fun x => bump a₂ b₂ x * phiN N c d x) s)
    (hact_start : action (fun s => γ s + h₁ s) = A)
    (hv₁_bd : ∀ τ ∈ Icc (0 : ℝ) 1,
      |(A - action (fun s => γ s + (1 - τ) • h₁ s) -
          r₀ * ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiN N c d s) * Ω (Pi.single (compPair j₂).1 1) (deriv γ s)) /
        (r₀ * (- ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiNPerp N c d s) *
          deriv (fun x => bump a₂ b₂ x * phiN N c d x) s))| < r₀) :
    let ep : V := Pi.single (compPair j₂).1 1
    let eq : V := Pi.single (compPair j₂).2 1
    let f : ℝ → ℝ := fun s => bump a₂ b₂ s * phiN N c d s
    let g : ℝ → ℝ := fun s => bump a₂ b₂ s * phiNPerp N c d s
    let C1 : ℝ := ∫ s in (0 : ℝ)..1, f s * Ω ep (deriv γ s)
    let AN : ℝ := - ∫ s in (0 : ℝ)..1, g s * deriv f s
    let v₀ : ℝ := -C1 / AN
    let v_end : ℝ := (A - action γ - r₀ * C1) / (r₀ * AN)
    Isotopic (fun s => γ s + h₁ s + ((r₀ * f s) • ep + (v₀ * g s) • eq))
      (fun s => γ s + ((r₀ * f s) • ep + (v_end * g s) • eq)) := by
  intro ep eq f g C1 AN v₀ v_end
  have hχ_cd := bump_contDiff ha₂ hab₂ hb₂
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := hχ_cd.mul (phiN_contDiff N c d)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hχ_cd.mul (phiNPerp_contDiff N c d)
  have hf_p : ∀ s, f (s + 1) = f s := fun s => by simp [f, bump_periodic, phiN_periodic]
  have hg_p : ∀ s, g (s + 1) = g s := fun s => by simp [g, bump_periodic, phiNPerp_periodic]
  let Γ_fade : ℝ → ℝ → V := fun τ s => γ s + (1 - τ) • h₁ s
  have hΓ_fade_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ_fade p.1 p.2) :=
    (hγ.1.comp contDiff_snd).add ((contDiff_const.sub contDiff_fst).smul (hh₁.comp contDiff_snd))
  let v₁ : ℝ → ℝ := fun τ => (A - action (Γ_fade τ) - r₀ * C1) / (r₀ * AN)
  have hv₁_cd : ContDiff ℝ (⊤ : ℕ∞) v₁ :=
    ((contDiff_const.sub (contDiff_action_param hΓ_fade_cd)).sub contDiff_const).div_const (r₀ * AN)
  have hv₁_0 : v₁ 0 = v₀ := by
    have h0 : Γ_fade 0 = fun s => γ s + h₁ s := by ext s i; simp [Γ_fade]
    dsimp only [v₁, v₀]
    rw [h0, hact_start]
    field_simp [hr₀_pos.ne', hAN_pos.ne']; ring
  have hv₁_1 : v₁ 1 = v_end := by
    have h1 : Γ_fade 1 = γ := by ext s i; simp [Γ_fade]
    dsimp only [v₁, v_end]; rw [h1]
  have hact_init : action (fun s => γ s + h₁ s + ((r₀ * f s) • ep + (v₀ * g s) • eq)) = A := by
    have hh2_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s => (r₀ * f s) • ep + (v₀ * g s) • eq) :=
      ((contDiff_const.mul hf_cd).smul contDiff_const).add ((contDiff_const.mul hg_cd).smul contDiff_const)
    have hdj := disjoint_deriv_zero_of_supp (h₁ := h₁) (h₂ := fun s => (r₀ * f s) • ep + (v₀ * g s) • eq)
      hh₁p (fun s => by simp [hf_p s, hg_p s]) ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj hsupp₁
      (fun s hs hnot => by simp [f, g, bump_eq_zero_of_not_Ioo hab₂ hs hnot])
    rw [action_add_disjoint hγ.1 hh₁ hh2_cd hdj]
    have hha := helix_action_formula hγ.1 hγ.2.1 hχ_cd (bump_periodic a₂ b₂) j₂ N c d r₀ v₀
    have hfun : (fun s => γ s + ((r₀ * f s) • ep + (v₀ * g s) • eq)) =
        fun s => γ s + (r₀ * f s) • ep + (v₀ * g s) • eq := by ext s i; simp; ring
    rw [hfun, hha, hC2, hact_start]
    have hcancel : r₀ * v₀ * AN = -(r₀ * C1) := by
      dsimp only [v₀]; rw [mul_assoc, div_mul_cancel₀ _ hAN_pos.ne']; ring
    linarith
  refine ⟨fun τ s => γ s + (1 - τ) • h₁ s + ((r₀ * f s) • ep + (v₁ τ * g s) • eq),
    ?_, ?_, ?_, ?_⟩
  · exact hΓ_fade_cd.add (((contDiff_const.mul (hf_cd.comp contDiff_snd)).smul contDiff_const).add
      (((hv₁_cd.comp contDiff_fst).mul (hg_cd.comp contDiff_snd)).smul contDiff_const))
  · ext s i; simp [hv₁_0]
  · ext s i; simp [hv₁_1]
  · intro τ hτ
    have h1τ_nn : 0 ≤ 1 - τ := by linarith [hτ.2]
    have h1τ_le : 1 - τ ≤ 1 := by linarith [hτ.1]
    have h1_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s => (1 - τ) • h₁ s) :=
      (contDiff_const (c := (1 - τ : ℝ))).smul hh₁
    have h2_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s => (r₀ * f s) • ep + (v₁ τ * g s) • eq) :=
      (((contDiff_const (c := r₀)).mul hf_cd).smul (contDiff_const (c := ep))).add
        (((contDiff_const (c := v₁ τ)).mul hg_cd).smul (contDiff_const (c := eq)))
    have hloop_τ : IsLoop (fun s => γ s + (1 - τ) • h₁ s + ((r₀ * f s) • ep + (v₁ τ * g s) • eq)) := by
      refine isLoop_add_two_helices hγ
        h1_cd (fun s => by simp [hh₁p s])
        h2_cd (fun s => by simp [hf_p s, hg_p s])
        ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj hmon₁ hmon₂ hclr₁ hclr₂
        (fun s hs hnot => by simp [hsupp₁ s hs hnot])
        (fun s hs hnot => by simp [f, g, bump_eq_zero_of_not_Ioo hab₂ hs hnot])
        (fun s => by simp [hzero₁ s])
        (fun s => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ep, eq]
          rw [Pi.single_eq_of_ne (compPair_ne_fst j₂).symm, Pi.single_eq_of_ne (compPair_ne_snd j₂).symm]
          simp)
        (fun s => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1τ_nn]
          have := hbd₁ s; nlinarith [norm_nonneg (h₁ s)])
        (fun s => helix_norm_lt hcd hr₀_pos hr₀_lt (by rw [abs_of_pos hr₀_pos]) (hv₁_bd τ hτ) s)
    refine ⟨hloop_τ, ?_⟩
    rw [hact_init]
    have hdj := disjoint_deriv_zero_of_supp (h₁ := fun s => (1 - τ) • h₁ s)
      (h₂ := fun s => (r₀ * f s) • ep + (v₁ τ * g s) • eq)
      (fun s => by simp [hh₁p s]) (fun s => by simp [hf_p s, hg_p s])
      ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj
      (fun s hs hnot => by simp [hsupp₁ s hs hnot])
      (fun s hs hnot => by simp [f, g, bump_eq_zero_of_not_Ioo hab₂ hs hnot])
    change action (fun s => γ s + (1 - τ) • h₁ s + ((r₀ * f s) • ep + (v₁ τ * g s) • eq)) = A
    rw [action_add_disjoint hγ.1 h1_cd h2_cd hdj]
    have hha := helix_action_formula hγ.1 hγ.2.1 hχ_cd (bump_periodic a₂ b₂) j₂ N c d r₀ (v₁ τ)
    have hfun : (fun s => γ s + ((r₀ * f s) • ep + (v₁ τ * g s) • eq)) =
        fun s => γ s + (r₀ * f s) • ep + (v₁ τ * g s) • eq := by ext s i; simp; ring
    rw [hfun, hha, hC2]
    change action (Γ_fade τ) + (action γ + r₀ * C1 + v₁ τ * 0 + r₀ * v₁ τ * AN) - action γ = A
    have hcancel : r₀ * v₁ τ * AN = A - action (Γ_fade τ) - r₀ * C1 := by
      dsimp only [v₁]
      have hne : r₀ * AN ≠ 0 := mul_ne_zero hr₀_pos.ne' hAN_pos.ne'
      calc r₀ * ((A - action (Γ_fade τ) - r₀ * C1) / (r₀ * AN)) * AN
          = (A - action (Γ_fade τ) - r₀ * C1) / (r₀ * AN) * (r₀ * AN) := by ring
        _ = A - action (Γ_fade τ) - r₀ * C1 := div_mul_cancel₀ _ hne
    linarith

/-- Substep D: slide `Γ t` from `t₀` to `t₁` with a single active helix on window 2 keeping action `A`. -/
lemma isotopic_helix_slide {Γ : ℝ → ℝ → V}
    (hΓ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ p.1 p.2))
    {t₀ t₁ : ℝ} (ht01 : t₀ ≤ t₁) (hloop : ∀ t ∈ Icc t₀ t₁, IsLoop (Γ t))
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < 1)
    (hdisj : Disjoint (Icc a₁ b₁) (Icc a₂ b₂))
    {j₂ : Fin 4}
    (hmon₂ : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc a₂ b₂, deriv (Γ t) s j₂ ≠ 0)
    {ε₂ : ℝ} (hε₂_pos : 0 < ε₂)
    (hclr₂ : ∀ t ∈ Icc t₀ t₁,
      ∀ s₁ ∈ Icc (a₂ + (b₂ - a₂) / 4) (b₂ - (b₂ - a₂) / 4),
      ∀ s₂ ∈ Ico (0 : ℝ) 1, s₂ ∉ Ioo a₂ b₂ → 2 * ε₂ ≤ ‖Γ t s₁ - Γ t s₂‖)
    {N : ℕ} {c d r₀ A : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) (hr₀_pos : 0 < r₀) (hr₀_lt_ε₂ : r₀ < ε₂)
    (hK_pos : ∀ t ∈ Icc t₀ t₁,
      0 < r₀ * (- ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiNPerp N c d s) *
            deriv (fun x => bump a₂ b₂ x * phiN N c d x) s) +
          ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiNPerp N c d s) * Ω (Pi.single (compPair j₂).2 1) (deriv (Γ t) s))
    (hv₂_bd : ∀ t ∈ Icc t₀ t₁,
      |(A - action (Γ t) -
          r₀ * ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiN N c d s) * Ω (Pi.single (compPair j₂).1 1) (deriv (Γ t) s)) /
        (r₀ * (- ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiNPerp N c d s) *
            deriv (fun x => bump a₂ b₂ x * phiN N c d x) s) +
          ∫ s in (0 : ℝ)..1, (bump a₂ b₂ s * phiNPerp N c d s) * Ω (Pi.single (compPair j₂).2 1) (deriv (Γ t) s))| < r₀) :
    let ep : V := Pi.single (compPair j₂).1 1
    let eq : V := Pi.single (compPair j₂).2 1
    let f : ℝ → ℝ := fun s => bump a₂ b₂ s * phiN N c d s
    let g : ℝ → ℝ := fun s => bump a₂ b₂ s * phiNPerp N c d s
    let AN : ℝ := - ∫ s in (0 : ℝ)..1, g s * deriv f s
    let vOf : ℝ → ℝ := fun t =>
      (A - action (Γ t) - r₀ * ∫ s in (0 : ℝ)..1, f s * Ω ep (deriv (Γ t) s)) /
      (r₀ * AN + ∫ s in (0 : ℝ)..1, g s * Ω eq (deriv (Γ t) s))
    Isotopic (fun s => Γ t₀ s + ((r₀ * f s) • ep + (vOf t₀ * g s) • eq))
      (fun s => Γ t₁ s + ((r₀ * f s) • ep + (vOf t₁ * g s) • eq)) := by
  intro ep eq f g AN vOf
  have hχ_cd := bump_contDiff ha₂ hab₂ hb₂
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := hχ_cd.mul (phiN_contDiff N c d)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hχ_cd.mul (phiNPerp_contDiff N c d)
  have hf_p : ∀ s, f (s + 1) = f s := fun s => by simp [f, bump_periodic, phiN_periodic]
  have hg_p : ∀ s, g (s + 1) = g s := fun s => by simp [g, bump_periodic, phiNPerp_periodic]
  let C1 : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, f s * Ω ep (deriv (Γ t) s)
  let C2 : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, g s * Ω eq (deriv (Γ t) s)
  have hC1_cd : ContDiff ℝ (⊤ : ℕ∞) C1 := by
    refine contDiff_intervalIntegral ?_
    have hdΓ := contDiff_deriv_snd hΓ
    refine (hf_cd.comp contDiff_snd).mul ?_
    unfold Ω ω
    exact ((contDiff_const.mul ((contDiff_apply ℝ ℝ 2).comp hdΓ)).add
      (contDiff_const.mul ((contDiff_apply ℝ ℝ 3).comp hdΓ))).sub
      ((((contDiff_apply ℝ ℝ 0).comp hdΓ).mul contDiff_const).add
        (((contDiff_apply ℝ ℝ 1).comp hdΓ).mul contDiff_const))
  have hC2_cd : ContDiff ℝ (⊤ : ℕ∞) C2 := by
    refine contDiff_intervalIntegral ?_
    have hdΓ := contDiff_deriv_snd hΓ
    refine (hg_cd.comp contDiff_snd).mul ?_
    unfold Ω ω
    exact ((contDiff_const.mul ((contDiff_apply ℝ ℝ 2).comp hdΓ)).add
      (contDiff_const.mul ((contDiff_apply ℝ ℝ 3).comp hdΓ))).sub
      ((((contDiff_apply ℝ ℝ 0).comp hdΓ).mul contDiff_const).add
        (((contDiff_apply ℝ ℝ 1).comp hdΓ).mul contDiff_const))
  let ts : ℝ → ℝ := fun τ => t₀ + smoothStep τ * (t₁ - t₀)
  have hts_cd : ContDiff ℝ (⊤ : ℕ∞) ts := contDiff_const.add (smoothStep_contDiff.mul contDiff_const)
  have hts_mem : ∀ τ : ℝ, ts τ ∈ Icc t₀ t₁ := fun τ => by
    have hsm := smoothStep_mem_Icc τ
    exact ⟨by nlinarith [hsm.1], by nlinarith [hsm.2]⟩
  have hts_0 : ts 0 = t₀ := by simp [ts, smoothStep_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hts_1 : ts 1 = t₁ := by simp [ts, smoothStep_one_of_ge (by norm_num : (3 / 4 : ℝ) ≤ 1)]
  let K : ℝ → ℝ := fun τ => r₀ * AN + C2 (ts τ)
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) K := contDiff_const.add (hC2_cd.comp hts_cd)
  have hK_pos' : ∀ τ : ℝ, 0 < K τ := fun τ => hK_pos (ts τ) (hts_mem τ)
  let v₂ : ℝ → ℝ := fun τ => vOf (ts τ)
  have hv₂_cd : ContDiff ℝ (⊤ : ℕ∞) v₂ :=
    ((contDiff_const.sub ((contDiff_action_param hΓ).comp hts_cd)).sub
      (contDiff_const.mul (hC1_cd.comp hts_cd))).div hK_cd (fun τ => (hK_pos' τ).ne')
  have hact_t : ∀ t ∈ Icc t₀ t₁, action (fun s => Γ t s + ((r₀ * f s) • ep + (vOf t * g s) • eq)) = A := by
    intro t ht
    have hha := helix_action_formula (hloop t ht).1 (hloop t ht).2.1 hχ_cd (bump_periodic a₂ b₂) j₂ N c d r₀ (vOf t)
    have hfun : (fun s => Γ t s + ((r₀ * f s) • ep + (vOf t * g s) • eq)) =
        fun s => Γ t s + (r₀ * f s) • ep + (vOf t * g s) • eq := by ext s i; simp; ring
    rw [hfun, hha]
    change action (Γ t) + r₀ * C1 t + vOf t * C2 t + r₀ * vOf t * AN = A
    have hcancel : vOf t * (r₀ * AN + C2 t) = A - action (Γ t) - r₀ * C1 t :=
      div_mul_cancel₀ _ (hK_pos t ht).ne'
    linarith
  refine ⟨fun τ s => Γ (ts τ) s + ((r₀ * f s) • ep + (v₂ τ * g s) • eq), ?_, ?_, ?_, ?_⟩
  · exact (hΓ.comp ((hts_cd.comp contDiff_fst).prodMk contDiff_snd)).add
      (((contDiff_const.mul (hf_cd.comp contDiff_snd)).smul contDiff_const).add
        (((hv₂_cd.comp contDiff_fst).mul (hg_cd.comp contDiff_snd)).smul contDiff_const))
  · ext s i; simp [v₂, hts_0]
  · ext s i; simp [v₂, hts_1]
  · intro τ _
    have htsτ := hts_mem τ
    refine ⟨?_, by rw [hact_t (ts τ) htsτ, hact_t t₀ ⟨le_rfl, ht01⟩]⟩
    have h1_ex : ∃ j₁' : Fin 4, deriv (Γ (ts τ)) ((a₁ + b₁) / 2) j₁' ≠ 0 := by
      by_contra hall; push Not at hall
      exact (hloop (ts τ) htsτ).2.2.2 ((a₁ + b₁) / 2) (funext hall)
    rcases h1_ex with ⟨j₁', hj₁'⟩
    have hcont_j : Continuous (fun s => deriv (Γ (ts τ)) s j₁') :=
      (continuous_apply j₁').comp ((hloop (ts τ) htsτ).1.continuous_deriv (by simp))
    have hopen : IsOpen {s : ℝ | deriv (Γ (ts τ)) s j₁' ≠ 0} := isOpen_ne.preimage hcont_j
    obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp hopen ((a₁ + b₁) / 2) hj₁'
    let ρ : ℝ := min ((b₁ - a₁) / 4) (δ' / 2)
    have hρ_pos : 0 < ρ := lt_min (by linarith) (half_pos hδ'_pos)
    let a₁' := (a₁ + b₁) / 2 - ρ
    let b₁' := (a₁ + b₁) / 2 + ρ
    have ha₁' : 0 < a₁' := by have : ρ ≤ (b₁ - a₁) / 4 := min_le_left _ _; dsimp only [a₁']; linarith
    have hab₁' : a₁' < b₁' := by dsimp only [a₁', b₁']; linarith
    have hb₁' : b₁' < 1 := by have : ρ ≤ (b₁ - a₁) / 4 := min_le_left _ _; dsimp only [b₁']; linarith
    have hdisj' : Disjoint (Icc a₁' b₁') (Icc a₂ b₂) :=
      hdisj.mono_left (fun x hx => by
        have : ρ ≤ (b₁ - a₁) / 4 := min_le_left _ _
        exact ⟨by dsimp only [a₁'] at hx; linarith [hx.1], by dsimp only [b₁'] at hx; linarith [hx.2]⟩)
    have hmon₁' : ∀ s ∈ Icc a₁' b₁', deriv (Γ (ts τ)) s j₁' ≠ 0 := by
      intro s hs; apply hδ'_sub; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : ρ ≤ δ' / 2 := min_le_right _ _
      dsimp only [a₁', b₁'] at hs; constructor <;> linarith [hs.1, hs.2]
    obtain ⟨ε₁', hε₁'_pos, hclr₁'⟩ := exists_clearance hΓ ht01 hloop ha₁' hab₁' hb₁'
    have h2_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s => (r₀ * f s) • ep + (v₂ τ * g s) • eq) :=
      (((contDiff_const (c := r₀)).mul hf_cd).smul (contDiff_const (c := ep))).add
        (((contDiff_const (c := v₂ τ)).mul hg_cd).smul (contDiff_const (c := eq)))
    have hloop_swapped := isLoop_add_two_helices (hloop (ts τ) htsτ)
      h2_cd (fun s => by simp [hf_p s, hg_p s])
      (contDiff_const (c := (0 : V))) (fun _ => rfl)
      ha₂ hab₂ hb₂ ha₁' hab₁' hb₁' hdisj'.symm
      (hmon₂ (ts τ) htsτ) hmon₁'
      (hclr₂ (ts τ) htsτ) (hclr₁' (ts τ) htsτ)
      (fun s hs hnot => by simp [f, g, bump_eq_zero_of_not_Ioo hab₂ hs hnot])
      (fun _ _ _ => rfl)
      (fun s => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ep, eq]
        rw [Pi.single_eq_of_ne (compPair_ne_fst j₂).symm, Pi.single_eq_of_ne (compPair_ne_snd j₂).symm]
        simp)
      (fun _ => rfl)
      (fun s => helix_norm_lt hcd hr₀_pos hr₀_lt_ε₂ (by rw [abs_of_pos hr₀_pos]) (hv₂_bd (ts τ) htsτ) s)
      (fun _ => by simpa using lt_min hε₂_pos hε₁'_pos)
    simpa only [add_zero] using hloop_swapped

lemma abs_integral_mul_Ω_le {γ : ℝ → V} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v : V) {M : ℝ}
    (hφ_bd : ∀ s, |φ s| ≤ 1) (hΩ_bd : ∀ s ∈ Icc (0 : ℝ) 1, |Ω v (deriv γ s)| ≤ M) :
    |∫ s in (0 : ℝ)..1, φ s * Ω v (deriv γ s)| ≤ M := by
  calc |∫ s in (0 : ℝ)..1, φ s * Ω v (deriv γ s)|
      ≤ ∫ s in (0 : ℝ)..1, |φ s * Ω v (deriv γ s)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _s in (0 : ℝ)..1, M := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const (fun s hs => ?_)
        · have hd := hγ.continuous_deriv (by simp)
          refine (hφ.continuous.mul ?_).abs.intervalIntegrable 0 1
          unfold Ω ω
          exact ((continuous_const.mul ((continuous_apply 2).comp hd)).add
            (continuous_const.mul ((continuous_apply 3).comp hd))).sub
            ((((continuous_apply 0).comp hd).mul continuous_const).add
              (((continuous_apply 1).comp hd).mul continuous_const))
        · rw [abs_mul]
          have h1 := hφ_bd s; have h2 := hΩ_bd s hs
          nlinarith [abs_nonneg (φ s), abs_nonneg (Ω v (deriv γ s))]
    _ = M := by simp

/-- Master step: hand off perturbation `h₁` (on window 1 at `t₀`) to a new perturbation `h₂` (on disjoint
window 2) and slide `Γ` from `t₀` to `t₁` while keeping action constant. -/
lemma step_handoff_and_slide {Γ : ℝ → ℝ → V}
    (hΓ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ p.1 p.2))
    {t₀ t₁ : ℝ} (ht01 : t₀ ≤ t₁) (hloop : ∀ t ∈ Icc t₀ t₁, IsLoop (Γ t))
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < 1)
    (hdisj : Disjoint (Icc a₁ b₁) (Icc a₂ b₂))
    {j₁ j₂ : Fin 4}
    (hmon₁ : ∀ s ∈ Icc a₁ b₁, deriv (Γ t₀) s j₁ ≠ 0)
    (hmon₂ : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc a₂ b₂, deriv (Γ t) s j₂ ≠ 0)
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁)
    (hclr₁ : ∀ s₁ ∈ Icc (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4),
      ∀ s₂ ∈ Ico (0 : ℝ) 1, s₂ ∉ Ioo a₁ b₁ → 2 * ε₁ ≤ ‖Γ t₀ s₁ - Γ t₀ s₂‖)
    {h₁ : ℝ → V} (hh₁ : ContDiff ℝ (⊤ : ℕ∞) h₁) (hh₁p : ∀ s, h₁ (s + 1) = h₁ s)
    (hsupp₁ : ∀ s ∈ Ico (0 : ℝ) 1, s ∉ Ioo (a₁ + (b₁ - a₁) / 4) (b₁ - (b₁ - a₁) / 4) → h₁ s = 0)
    (hzero₁ : ∀ s, h₁ s j₁ = 0) (hbd₁ : ∀ s, ‖h₁ s‖ < ε₁)
    {A : ℝ} (hact_start : action (fun s => Γ t₀ s + h₁ s) = A) :
    ∃ (ε₂ : ℝ) (h₂ : ℝ → V),
      0 < ε₂ ∧
      (∀ s₁ ∈ Icc (a₂ + (b₂ - a₂) / 4) (b₂ - (b₂ - a₂) / 4),
        ∀ s₂ ∈ Ico (0 : ℝ) 1, s₂ ∉ Ioo a₂ b₂ → 2 * ε₂ ≤ ‖Γ t₁ s₁ - Γ t₁ s₂‖) ∧
      ContDiff ℝ (⊤ : ℕ∞) h₂ ∧ (∀ s, h₂ (s + 1) = h₂ s) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, s ∉ Ioo (a₂ + (b₂ - a₂) / 4) (b₂ - (b₂ - a₂) / 4) → h₂ s = 0) ∧
      (∀ s, h₂ s j₂ = 0) ∧ (∀ s, ‖h₂ s‖ < ε₂) ∧
      action (fun s => Γ t₁ s + h₂ s) = A ∧
      Isotopic (fun s => Γ t₀ s + h₁ s) (fun s => Γ t₁ s + h₂ s) ∧
      (t₀ = t₁ → action (Γ t₁) = A → Isotopic (fun s => Γ t₁ s + h₂ s) (Γ t₁)) := by
  obtain ⟨ε₂, hε₂_pos, hclr₂⟩ := exists_clearance hΓ ht01 hloop ha₂ hab₂ hb₂
  let r₀ : ℝ := min ε₁ ε₂ / 2
  have hr₀_pos : 0 < r₀ := half_pos (lt_min hε₁_pos hε₂_pos)
  have hr₀_lt : r₀ < min ε₁ ε₂ := half_lt_self (lt_min hε₁_pos hε₂_pos)
  have hr₀_lt_ε₂ : r₀ < ε₂ := lt_of_lt_of_le hr₀_lt (min_le_right _ _)
  let χ : ℝ → ℝ := bump a₂ b₂
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := bump_contDiff ha₂ hab₂ hb₂
  have hχ_p : ∀ s, χ (s + 1) = χ s := bump_periodic a₂ b₂
  let Iχ : ℝ := ∫ s in (0 : ℝ)..1, (χ s) ^ 2
  have hIχ_pos : 0 < Iχ := bump_integral_sq_pos ha₂ hab₂ hb₂
  let Bχ : ℝ := ∫ s in (0 : ℝ)..1, (|deriv (fun x => (χ x) ^ 2) s| + |χ s * deriv χ s|)
  let ep : V := Pi.single (compPair j₂).1 1
  let eq : V := Pi.single (compPair j₂).2 1
  have hMΩ_ex : ∃ MΩ : ℝ, 0 ≤ MΩ ∧ ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (0 : ℝ) 1,
      |Ω ep (deriv (Γ t) s)| ≤ MΩ ∧ |Ω eq (deriv (Γ t) s)| ≤ MΩ := by
    have hdΓ := contDiff_deriv_snd hΓ
    have hcont : Continuous (fun p : ℝ × ℝ => |Ω ep (deriv (Γ p.1) p.2)| + |Ω eq (deriv (Γ p.1) p.2)|) := by
      have hc : ∀ v : V, Continuous (fun p : ℝ × ℝ => Ω v (deriv (Γ p.1) p.2)) := fun v => by
        unfold Ω ω
        exact ((continuous_const.mul ((continuous_apply 2).comp hdΓ.continuous)).add
          (continuous_const.mul ((continuous_apply 3).comp hdΓ.continuous))).sub
          ((((continuous_apply 0).comp hdΓ.continuous).mul continuous_const).add
            (((continuous_apply 1).comp hdΓ.continuous).mul continuous_const))
      exact (hc ep).abs.add (hc eq).abs
    obtain ⟨pM, _, hpM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨(t₀, 0), ⟨le_rfl, ht01⟩, ⟨le_rfl, zero_le_one⟩⟩ hcont.continuousOn
    refine ⟨|Ω ep (deriv (Γ pM.1) pM.2)| + |Ω eq (deriv (Γ pM.1) pM.2)|,
      add_nonneg (abs_nonneg _) (abs_nonneg _), fun t ht s hs => ?_⟩
    have hle : |Ω ep (deriv (Γ t) s)| + |Ω eq (deriv (Γ t) s)| ≤
        |Ω ep (deriv (Γ pM.1) pM.2)| + |Ω eq (deriv (Γ pM.1) pM.2)| := hpM (a := (t, s)) ⟨ht, hs⟩
    exact ⟨by linarith [abs_nonneg (Ω eq (deriv (Γ t) s))], by linarith [abs_nonneg (Ω ep (deriv (Γ t) s))]⟩
  rcases hMΩ_ex with ⟨MΩ, hMΩ_nn, hMΩ⟩
  have hMA_ex : ∃ MA : ℝ, 0 ≤ MA ∧ ∀ t ∈ Icc t₀ t₁, |A - action (Γ t)| ≤ MA := by
    have hcont : Continuous (fun t => |A - action (Γ t)|) :=
      (continuous_const.sub (contDiff_action_param hΓ).continuous).abs
    obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, le_rfl, ht01⟩ hcont.continuousOn
    exact ⟨|A - action (Γ tM)|, abs_nonneg _, fun t ht => htM ht⟩
  rcases hMA_ex with ⟨MA, hMA_nn, hMA⟩
  let Γ_fade : ℝ → ℝ → V := fun τ s => Γ t₀ s + (1 - τ) • h₁ s
  have hΓ_fade_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ_fade p.1 p.2) :=
    ((hΓ.comp (contDiff_const.prodMk contDiff_snd))).add
      ((contDiff_const.sub contDiff_fst).smul (hh₁.comp contDiff_snd))
  have hMH_ex : ∃ MH : ℝ, 0 ≤ MH ∧ ∀ τ ∈ Icc (0 : ℝ) 1, |A - action (Γ_fade τ)| ≤ MH := by
    have hcont : Continuous (fun τ => |A - action (Γ_fade τ)|) :=
      (continuous_const.sub (contDiff_action_param hΓ_fade_cd).continuous).abs
    obtain ⟨τM, _, hτM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont.continuousOn
    exact ⟨|A - action (Γ_fade τM)|, abs_nonneg _, fun τ hτ => hτM hτ⟩
  rcases hMH_ex with ⟨MH, hMH_nn, hMH⟩
  let target : ℝ := (Bχ + (MΩ + 1) / r₀ + (MA + MH + r₀ * MΩ + MΩ + 1) / (r₀ ^ 2) + 1) / (π * Iχ)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max target 1)
  have hN_ge1 : 1 ≤ N := by
    have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    exact_mod_cast h1.le
  have hAN_lb_target : (MΩ + 1) / r₀ + (MA + MH + r₀ * MΩ + MΩ + 1) / (r₀ ^ 2) + 1 < π * (N : ℝ) * Iχ - Bχ := by
    have hgt : target < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    have hpiI : 0 < π * Iχ := mul_pos Real.pi_pos hIχ_pos
    have hmul : target * (π * Iχ) < (N : ℝ) * (π * Iχ) := mul_lt_mul_of_pos_right hgt hpiI
    have hsimp : target * (π * Iχ) = Bχ + (MΩ + 1) / r₀ + (MA + MH + r₀ * MΩ + MΩ + 1) / (r₀ ^ 2) + 1 :=
      div_mul_cancel₀ _ hpiI.ne'
    linarith
  have hγ₀_loop : IsLoop (Γ t₀) := hloop t₀ ⟨le_rfl, ht01⟩
  obtain ⟨c, d, hcd, hC2_t0⟩ := exists_phase_C2_zero hγ₀_loop.1 hχ_cd j₂ N
  let f : ℝ → ℝ := fun s => χ s * phiN N c d s
  let g : ℝ → ℝ := fun s => χ s * phiNPerp N c d s
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := hχ_cd.mul (phiN_contDiff N c d)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hχ_cd.mul (phiNPerp_contDiff N c d)
  have hf_p : ∀ s, f (s + 1) = f s := fun s => by simp [f, hχ_p s, phiN_periodic]
  have hg_p : ∀ s, g (s + 1) = g s := fun s => by simp [g, hχ_p s, phiNPerp_periodic]
  let AN : ℝ := - ∫ s in (0 : ℝ)..1, g s * deriv f s
  have hAN_ge : π * (N : ℝ) * Iχ - Bχ ≤ AN := helix_AN_lower_bound hχ_cd hχ_p hcd hN_ge1
  have hAN_big : (MΩ + 1) / r₀ + (MA + MH + r₀ * MΩ + MΩ + 1) / (r₀ ^ 2) + 1 < AN :=
    lt_of_lt_of_le hAN_lb_target hAN_ge
  have hnum_nn : 0 ≤ MA + MH + r₀ * MΩ + MΩ + 1 := by
    have hrm : 0 ≤ r₀ * MΩ := mul_nonneg hr₀_pos.le hMΩ_nn
    linarith
  have hdiv_nn : 0 ≤ (MA + MH + r₀ * MΩ + MΩ + 1) / r₀ := div_nonneg hnum_nn hr₀_pos.le
  have hAN_pos : 0 < AN := by
    have h1 : 0 ≤ (MΩ + 1) / r₀ := div_nonneg (by linarith) hr₀_pos.le
    have h2 : 0 ≤ (MA + MH + r₀ * MΩ + MΩ + 1) / (r₀ ^ 2) := div_nonneg hnum_nn (sq_nonneg r₀)
    linarith
  have hr₀AN_gt : MΩ + 1 + (MA + MH + r₀ * MΩ + MΩ + 1) / r₀ < r₀ * AN := by
    have hmul := mul_lt_mul_of_pos_left hAN_big hr₀_pos
    have h1 : r₀ * ((MΩ + 1) / r₀) = MΩ + 1 := mul_div_cancel₀ _ hr₀_pos.ne'
    have h2 : r₀ * ((MA + MH + r₀ * MΩ + MΩ + 1) / r₀ ^ 2) = (MA + MH + r₀ * MΩ + MΩ + 1) / r₀ := by
      field_simp [hr₀_pos.ne']
    have hdist : r₀ * ((MΩ + 1) / r₀ + (MA + MH + r₀ * MΩ + MΩ + 1) / r₀ ^ 2 + 1) =
        MΩ + 1 + (MA + MH + r₀ * MΩ + MΩ + 1) / r₀ + r₀ := by
      rw [mul_add, mul_add, h1, h2, mul_one]
    linarith
  let C1 : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, f s * Ω ep (deriv (Γ t) s)
  let C2 : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, g s * Ω eq (deriv (Γ t) s)
  have hf_le1 : ∀ s, |f s| ≤ 1 := fun s => by
    rw [show f s = χ s * phiN N c d s from rfl, abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
    calc χ s * |phiN N c d s| ≤ 1 * 1 :=
          mul_le_mul (bump_le_one a₂ b₂ s) (abs_phiN_le hcd N s) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hg_le1 : ∀ s, |g s| ≤ 1 := fun s => by
    rw [show g s = χ s * phiNPerp N c d s from rfl, abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
    calc χ s * |phiNPerp N c d s| ≤ 1 * 1 :=
          mul_le_mul (bump_le_one a₂ b₂ s) (abs_phiNPerp_le hcd N s) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hC1_bd : ∀ t ∈ Icc t₀ t₁, |C1 t| ≤ MΩ := fun t ht =>
    abs_integral_mul_Ω_le (hloop t ht).1 hf_cd ep hf_le1 (fun s hs => (hMΩ t ht s hs).1)
  have hC2_bd : ∀ t ∈ Icc t₀ t₁, |C2 t| ≤ MΩ := fun t ht =>
    abs_integral_mul_Ω_le (hloop t ht).1 hg_cd eq hg_le1 (fun s hs => (hMΩ t ht s hs).2)
  have hv₀_lt : |-C1 t₀ / AN| < r₀ := by
    rw [abs_div, abs_neg, abs_of_pos hAN_pos, div_lt_iff₀ hAN_pos]
    have h1 := hC1_bd t₀ ⟨le_rfl, ht01⟩
    linarith
  have hv₁_bd : ∀ τ ∈ Icc (0 : ℝ) 1, |(A - action (Γ_fade τ) - r₀ * C1 t₀) / (r₀ * AN)| < r₀ := by
    intro τ hτ
    rw [abs_div, abs_of_pos (mul_pos hr₀_pos hAN_pos), div_lt_iff₀ (mul_pos hr₀_pos hAN_pos)]
    have h1 := hMH τ hτ
    have h2 := hC1_bd t₀ ⟨le_rfl, ht01⟩
    have htri := abs_sub (A - action (Γ_fade τ)) (r₀ * C1 t₀)
    rw [abs_mul, abs_of_pos hr₀_pos] at htri
    have hmul1 : r₀ * |C1 t₀| ≤ r₀ * MΩ := mul_le_mul_of_nonneg_left h2 hr₀_pos.le
    have hmul := mul_lt_mul_of_pos_left hr₀AN_gt hr₀_pos
    have hcancel : r₀ * ((MA + MH + r₀ * MΩ + MΩ + 1) / r₀) = MA + MH + r₀ * MΩ + MΩ + 1 :=
      mul_div_cancel₀ _ hr₀_pos.ne'
    have hrm1 : 0 ≤ r₀ * (MΩ + 1) := mul_nonneg hr₀_pos.le (by linarith)
    have hdist : r₀ * (MΩ + 1 + (MA + MH + r₀ * MΩ + MΩ + 1) / r₀) =
        r₀ * (MΩ + 1) + (MA + MH + r₀ * MΩ + MΩ + 1) := by rw [mul_add, hcancel]
    have hassoc : r₀ * (r₀ * AN) = r₀ * (r₀ * AN) := rfl
    linarith
  have hK_pos : ∀ t ∈ Icc t₀ t₁, 0 < r₀ * AN + C2 t := by
    intro t ht
    have hc2 := (abs_le.mp (hC2_bd t ht)).1
    linarith
  have hv₂_bd : ∀ t ∈ Icc t₀ t₁, |(A - action (Γ t) - r₀ * C1 t) / (r₀ * AN + C2 t)| < r₀ := by
    intro t ht
    rw [abs_div, abs_of_pos (hK_pos t ht), div_lt_iff₀ (hK_pos t ht)]
    have h1 := hMA t ht
    have h2 := hC1_bd t ht
    have h3 := (abs_le.mp (hC2_bd t ht)).1
    have htri := abs_sub (A - action (Γ t)) (r₀ * C1 t)
    rw [abs_mul, abs_of_pos hr₀_pos] at htri
    have hmul1 : r₀ * |C1 t| ≤ r₀ * MΩ := mul_le_mul_of_nonneg_left h2 hr₀_pos.le
    have hK_lb : (MA + MH + r₀ * MΩ + MΩ + 1) / r₀ < r₀ * AN + C2 t := by linarith
    have hmul := mul_lt_mul_of_pos_left hK_lb hr₀_pos
    have hcancel : r₀ * ((MA + MH + r₀ * MΩ + MΩ + 1) / r₀) = MA + MH + r₀ * MΩ + MΩ + 1 :=
      mul_div_cancel₀ _ hr₀_pos.ne'
    rw [hcancel] at hmul
    linarith
  let v₀ : ℝ := -C1 t₀ / AN
  let vOf : ℝ → ℝ := fun t => (A - action (Γ t) - r₀ * C1 t) / (r₀ * AN + C2 t)
  have hvOf_t0 : vOf t₀ = (A - action (Γ t₀) - r₀ * C1 t₀) / (r₀ * AN) := by
    dsimp only [vOf, C2, g, eq]; rw [hC2_t0, add_zero]
  have hAB := isotopic_helix_turn_on hγ₀_loop hh₁ hh₁p ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj
    hmon₁ (hmon₂ t₀ ⟨le_rfl, ht01⟩) hclr₁ (hclr₂ t₀ ⟨le_rfl, ht01⟩)
    hsupp₁ hzero₁ hbd₁ hcd hr₀_pos hr₀_lt hC2_t0 hAN_pos.ne' hv₀_lt
  have hC_step := isotopic_helix_fade hγ₀_loop hh₁ hh₁p ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj
    hmon₁ (hmon₂ t₀ ⟨le_rfl, ht01⟩) hclr₁ (hclr₂ t₀ ⟨le_rfl, ht01⟩)
    hsupp₁ hzero₁ hbd₁ hcd hr₀_pos hr₀_lt hC2_t0 hAN_pos hact_start hv₁_bd
  have hD_step := isotopic_helix_slide hΓ ht01 hloop ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj
    hmon₂ hε₂_pos hclr₂ hcd hr₀_pos hr₀_lt_ε₂ hK_pos hv₂_bd
  change Isotopic (fun s => Γ t₀ s + ((r₀ * f s) • ep + (vOf t₀ * g s) • eq))
      (fun s => Γ t₁ s + ((r₀ * f s) • ep + (vOf t₁ * g s) • eq)) at hD_step
  rw [hvOf_t0] at hD_step
  let h₂ : ℝ → V := fun s => (r₀ * f s) • ep + (vOf t₁ * g s) • eq
  have hh₂_cd : ContDiff ℝ (⊤ : ℕ∞) h₂ :=
    ((contDiff_const.mul hf_cd).smul contDiff_const).add ((contDiff_const.mul hg_cd).smul contDiff_const)
  have hh₂_p : ∀ s, h₂ (s + 1) = h₂ s := fun s => by simp [h₂, hf_p s, hg_p s]
  have htotal : Isotopic (fun s => Γ t₀ s + h₁ s) (fun s => Γ t₁ s + h₂ s) :=
    (hAB.trans hC_step).trans hD_step
  refine ⟨ε₂, h₂, hε₂_pos, hclr₂ t₁ ⟨ht01, le_rfl⟩, hh₂_cd, hh₂_p,
    fun s hs hnot => by simp [h₂, f, g, χ, bump_eq_zero_of_not_Ioo hab₂ hs hnot],
    fun s => by
      simp only [h₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ep, eq]
      rw [Pi.single_eq_of_ne (compPair_ne_fst j₂).symm, Pi.single_eq_of_ne (compPair_ne_snd j₂).symm]
      simp,
    fun s => helix_norm_lt hcd hr₀_pos hr₀_lt_ε₂ (by rw [abs_of_pos hr₀_pos]) (hv₂_bd t₁ ⟨ht01, le_rfl⟩) s,
    by rw [← htotal.action_eq, hact_start],
    htotal, ?_⟩
  intro ht_eq hact1
  subst ht_eq
  have hv₂_eq_v₀ : vOf t₀ = v₀ := by
    dsimp only [vOf, v₀, C2, g, eq]
    rw [hact1, hC2_t0, sub_self, zero_sub, add_zero]
    field_simp [hr₀_pos.ne', hAN_pos.ne']
  have hturn_off := (isotopic_helix_turn_on hγ₀_loop contDiff_const (fun _ => rfl)
    ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj
    hmon₁ (hmon₂ t₀ ⟨le_rfl, le_rfl⟩) hclr₁ (hclr₂ t₀ ⟨le_rfl, le_rfl⟩)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => by simpa using hε₁_pos)
    hcd hr₀_pos hr₀_lt hC2_t0 hAN_pos.ne' hv₀_lt).symm
  have h1 : (fun s => Γ t₀ s + (0 : V) + ((r₀ * f s) • ep + (v₀ * g s) • eq)) = fun s => Γ t₀ s + h₂ s := by
    ext s i; simp [h₂, hv₂_eq_v₀]
  have h2 : (fun s => Γ t₀ s + (0 : V)) = Γ t₀ := by ext s i; simp
  rwa [h1, h2] at hturn_off

/-- Two disjoint parameter windows centered at `1/4` and `3/4`. -/
def sideWin (δ : ℝ) (side : Bool) : ℝ × ℝ :=
  if side then (3 / 4 - δ, 3 / 4 + δ) else (1 / 4 - δ, 1 / 4 + δ)

/-- Any smooth isotopy between two embedded loops with the same action can be upgraded to an
action-preserving smooth isotopy. -/
lemma isotopic_of_smoothIsotopic {γ₁ γ₂ : ℝ → V} (hsm : SmoothIsotopic γ₁ γ₂)
    (hact : action γ₁ = action γ₂) : Isotopic γ₁ γ₂ := by
  rcases hsm with ⟨Γ, hΓ, h0, h1, hloop⟩
  let A : ℝ := action γ₁
  have hdΓ := contDiff_deriv_snd hΓ
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK.exists_isMinOn hne hdΓ.continuous.norm.continuousOn
  have hc_pos : 0 < ‖deriv (Γ p₀.1) p₀.2‖ := norm_pos_iff.mpr ((hloop p₀.1 hp₀_mem.1).2.2.2 p₀.2)
  let c_min : ℝ := ‖deriv (Γ p₀.1) p₀.2‖
  have huc := hK.uniformContinuousOn_of_continuous hdΓ.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (c_min / 2) (half_pos hc_pos)
  let δ : ℝ := min (1 / 8) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hδ₀_pos)
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀_pos)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 / δ₀)
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := lt_trans (div_pos two_pos hδ₀_pos) hm_gt
    exact_mod_cast this
  have hm_step : (1 : ℝ) / (m : ℝ) < δ₀ := by
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    rw [div_lt_iff₀ hmR]
    have h1 : 2 / δ₀ < (m : ℝ) := hm_gt
    have h2 : 2 < (m : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp h1
    linarith
  have hwin_bounds : ∀ side : Bool, 0 < (sideWin δ side).1 ∧ (sideWin δ side).1 < (sideWin δ side).2 ∧ (sideWin δ side).2 < 1 := by
    intro side; cases side <;> simp [sideWin] <;> refine ⟨by linarith, by linarith, by linarith⟩
  have hwin_disj : ∀ side : Bool, Disjoint (Icc (sideWin δ side).1 (sideWin δ side).2) (Icc (sideWin δ (!side)).1 (sideWin δ (!side)).2) := by
    intro side
    rw [Set.disjoint_left]
    intro x hx1 hx2
    cases side <;> simp [sideWin] at hx1 hx2 <;> linarith
  have hwin_mon : ∀ (side : Bool) (t₀ t₁ : ℝ), t₀ ∈ Icc (0 : ℝ) 1 → t₁ ∈ Icc (0 : ℝ) 1 →
      t₀ ≤ t₁ → t₁ - t₀ < δ₀ →
      ∃ j : Fin 4, ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (sideWin δ side).1 (sideWin δ side).2, deriv (Γ t) s j ≠ 0 := by
    intro side t₀ t₁ ht₀ ht₁ ht01 htd
    let sc : ℝ := if side then 3 / 4 else 1 / 4
    have hsc_mem : sc ∈ Icc (0 : ℝ) 1 := by cases side <;> simp [sc] <;> norm_num
    have hnorm_ge : c_min ≤ ‖deriv (Γ t₀) sc‖ := hp₀_min (a := (t₀, sc)) ⟨ht₀, hsc_mem⟩
    have hj_ex : ∃ j : Fin 4, c_min ≤ |deriv (Γ t₀) sc j| := by
      by_contra hall; push Not at hall
      have hlt : ‖deriv (Γ t₀) sc‖ < c_min := by
        rw [pi_norm_lt_iff hc_pos]
        intro j; rw [Real.norm_eq_abs]; exact hall j
      linarith
    rcases hj_ex with ⟨j, hj⟩
    refine ⟨j, fun t ht s hs h0 => ?_⟩
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht₀.1 ht.1, le_trans ht.2 ht₁.2⟩
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
      have hb := hwin_bounds side
      exact ⟨le_trans hb.1.le hs.1, le_trans hs.2 hb.2.2.le⟩
    have hdist_p : dist (t, s) (t₀, sc) < δ₀ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      cases side <;> simp [sideWin, sc] at hs ⊢ <;> constructor <;> linarith [hs.1, hs.2]
    have hdiff := hδ₀ (t, s) ⟨ht_mem, hs_mem⟩ (t₀, sc) ⟨ht₀, hsc_mem⟩ hdist_p
    rw [dist_eq_norm] at hdiff
    have hcoord : |deriv (Γ t) s j - deriv (Γ t₀) sc j| ≤ ‖deriv (Γ t) s - deriv (Γ t₀) sc‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (deriv (Γ t) s - deriv (Γ t₀) sc) j
    rw [h0, zero_sub, abs_neg] at hcoord
    linarith
  -- Induction along grid `t_k = k / m` for `0 ≤ k ≤ m`.
  have hind : ∀ k : ℕ, k ≤ m →
      ∃ (side : Bool) (j : Fin 4) (ε : ℝ) (h : ℝ → V),
        0 < ε ∧
        (∀ s ∈ Icc (sideWin δ side).1 (sideWin δ side).2, deriv (Γ ((k : ℝ) / (m : ℝ))) s j ≠ 0) ∧
        (∀ s₁ ∈ Icc ((sideWin δ side).1 + ((sideWin δ side).2 - (sideWin δ side).1) / 4)
            ((sideWin δ side).2 - ((sideWin δ side).2 - (sideWin δ side).1) / 4),
          ∀ s₂ ∈ Ico (0 : ℝ) 1, s₂ ∉ Ioo (sideWin δ side).1 (sideWin δ side).2 →
            2 * ε ≤ ‖Γ ((k : ℝ) / (m : ℝ)) s₁ - Γ ((k : ℝ) / (m : ℝ)) s₂‖) ∧
        ContDiff ℝ (⊤ : ℕ∞) h ∧ (∀ s, h (s + 1) = h s) ∧
        (∀ s ∈ Ico (0 : ℝ) 1,
          s ∉ Ioo ((sideWin δ side).1 + ((sideWin δ side).2 - (sideWin δ side).1) / 4)
            ((sideWin δ side).2 - ((sideWin δ side).2 - (sideWin δ side).1) / 4) → h s = 0) ∧
        (∀ s, h s j = 0) ∧ (∀ s, ‖h s‖ < ε) ∧
        action (fun s => Γ ((k : ℝ) / (m : ℝ)) s + h s) = A ∧
        Isotopic γ₁ (fun s => Γ ((k : ℝ) / (m : ℝ)) s + h s) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hb := hwin_bounds false
      obtain ⟨j, hj⟩ := hwin_mon false 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ le_rfl (by linarith)
      obtain ⟨ε, hε_pos, hclr⟩ := exists_clearance hΓ le_rfl (fun t ht => by
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        rw [ht0]; exact hloop 0 ⟨le_rfl, zero_le_one⟩) hb.1 hb.2.1 hb.2.2
      have h0div : ((0 : ℕ) : ℝ) / (m : ℝ) = 0 := by simp
      refine ⟨false, j, ε, fun _ => 0, hε_pos,
        by rw [h0div]; exact hj 0 ⟨le_rfl, le_rfl⟩,
        by rw [h0div]; exact hclr 0 ⟨le_rfl, le_rfl⟩,
        contDiff_const, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
        fun _ => by simpa using hε_pos,
        by rw [h0div]; simp [h0, A],
        by rw [h0div]; simpa [h0] using Isotopic.refl (h0 ▸ hloop 0 ⟨le_rfl, zero_le_one⟩)⟩
    | succ k ih =>
      intro hkm
      obtain ⟨side, j₁, ε₁, h₁, hε₁_pos, hmon₁, hclr₁, hh₁, hh₁p, hsupp₁, hzero₁, hbd₁, hact_k, hiso_k⟩ :=
        ih (Nat.le_of_succ_le hkm)
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      let tk : ℝ := (k : ℝ) / (m : ℝ)
      let tk1 : ℝ := ((k + 1 : ℕ) : ℝ) / (m : ℝ)
      have htk_mem : tk ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hmR.le,
         (div_le_one hmR).mpr (by exact_mod_cast Nat.le_of_succ_le hkm)⟩
      have htk1_mem : tk1 ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg (k + 1)) hmR.le,
         (div_le_one hmR).mpr (by exact_mod_cast hkm)⟩
      have htk_le : tk ≤ tk1 := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hmR.le
      have htk_diff : tk1 - tk < δ₀ := by
        have : tk1 - tk = 1 / (m : ℝ) := by dsimp only [tk, tk1]; push_cast; ring
        rw [this]; exact hm_step
      obtain ⟨j₂, hmon₂⟩ := hwin_mon (!side) tk tk1 htk_mem htk1_mem htk_le htk_diff
      have hb1 := hwin_bounds side
      have hb2 := hwin_bounds (!side)
      obtain ⟨ε₂, h₂, hε₂_pos, hclr₂, hh₂, hh₂p, hsupp₂, hzero₂, hbd₂, hact_k1, hiso_step, _⟩ :=
        step_handoff_and_slide hΓ htk_le (fun t ht => hloop t ⟨le_trans htk_mem.1 ht.1, le_trans ht.2 htk1_mem.2⟩)
          hb1.1 hb1.2.1 hb1.2.2 hb2.1 hb2.2.1 hb2.2.2 (hwin_disj side)
          hmon₁ hmon₂ hε₁_pos hclr₁ hh₁ hh₁p hsupp₁ hzero₁ hbd₁ hact_k
      exact ⟨!side, j₂, ε₂, h₂, hε₂_pos, hmon₂ tk1 ⟨htk_le, le_rfl⟩, hclr₂, hh₂, hh₂p, hsupp₂, hzero₂,
        hbd₂, hact_k1, hiso_k.trans hiso_step⟩
  obtain ⟨side, j₁, ε₁, h₁, hε₁_pos, hmon₁, hclr₁, hh₁, hh₁p, hsupp₁, hzero₁, hbd₁, hact_m, hiso_m⟩ :=
    hind m le_rfl
  have hm_div : (m : ℝ) / (m : ℝ) = 1 := div_self (by exact_mod_cast hm_pos.ne')
  rw [hm_div] at hmon₁ hclr₁ hact_m hiso_m
  -- Final turn-off at `t = 1` by handing off to `!side` on `[1, 1]`.
  obtain ⟨j₂, hmon₂⟩ := hwin_mon (!side) 1 1 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ le_rfl (by linarith)
  have hb1 := hwin_bounds side
  have hb2 := hwin_bounds (!side)
  obtain ⟨_, h₂, _, _, _, _, _, _, _, _, hiso_handoff, hiso_off⟩ :=
    step_handoff_and_slide hΓ le_rfl (fun t ht => by
      have ht1 : t = 1 := le_antisymm ht.2 ht.1
      rw [ht1]; exact hloop 1 ⟨zero_le_one, le_rfl⟩)
      hb1.1 hb1.2.1 hb1.2.2 hb2.1 hb2.2.1 hb2.2.2 (hwin_disj side)
      hmon₁ hmon₂ hε₁_pos hclr₁ hh₁ hh₁p hsupp₁ hzero₁ hbd₁ hact_m
  have hact_G1 : action (Γ 1) = A := by rw [h1, ← hact]
  have hfinal := (hiso_m.trans hiso_handoff).trans (hiso_off rfl hact_G1)
  rwa [h1] at hfinal

end OMA.Mo297150Proof

theorem OMA.solution : type_of% @OMA.S_mo_297150.main := by
  intro γ₁ γ₂ hγ₁ hγ₂ hact
  exact OMA.Mo297150Proof.isotopic_of_smoothIsotopic
    (OMA.Mo297150Proof.exists_smooth_isotopy hγ₁ hγ₂) hact
