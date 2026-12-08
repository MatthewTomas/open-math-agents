import OMAStatements.S_mo_342319

-- Problem: Spacetime symmetries
-- Upstream: formal-conjectures statements/mo-342319.lean:0 (declaration OMA.S_mo_342319.main)
-- Credit: @MatthewTomas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set Filter
open scoped Topology

namespace OMA.Mo342319Proof

open OMA.S_mo_342319

/-! ### Basic properties of the diagonal quadratic form `form s` -/

private lemma form_symm {n : ℕ} (s u v : V n) : form s u v = form s v u := by
  unfold form
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma form_add_left {n : ℕ} (s u₁ u₂ v : V n) :
    form s (u₁ + u₂) v = form s u₁ v + form s u₂ v := by
  unfold form
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; ring

private lemma form_add_right {n : ℕ} (s u v₁ v₂ : V n) :
    form s u (v₁ + v₂) = form s u v₁ + form s u v₂ := by
  rw [form_symm, form_add_left, form_symm s v₁ u, form_symm s v₂ u]

private lemma form_sub_left {n : ℕ} (s u₁ u₂ v : V n) :
    form s (u₁ - u₂) v = form s u₁ v - form s u₂ v := by
  unfold form
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]; ring

private lemma form_sub_right {n : ℕ} (s u v₁ v₂ : V n) :
    form s u (v₁ - v₂) = form s u v₁ - form s u v₂ := by
  rw [form_symm, form_sub_left, form_symm s v₁ u, form_symm s v₂ u]

private lemma form_smul_left {n : ℕ} (s : V n) (a : ℝ) (u v : V n) :
    form s (a • u) v = a * form s u v := by
  unfold form
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma form_smul_right {n : ℕ} (s : V n) (a : ℝ) (u v : V n) :
    form s u (a • v) = a * form s u v := by
  rw [form_symm, form_smul_left, form_symm]

private lemma form_neg_left {n : ℕ} (s u v : V n) : form s (-u) v = -form s u v := by
  simpa using form_smul_left s (-1) u v

private lemma form_neg_right {n : ℕ} (s u v : V n) : form s u (-v) = -form s u v := by
  simpa using form_smul_right s (-1) u v

private lemma form_zero_left {n : ℕ} (s v : V n) : form s 0 v = 0 := by
  simp [form]

private lemma form_zero_right {n : ℕ} (s u : V n) : form s u 0 = 0 := by
  simp [form]

private lemma form_nondeg {n : ℕ} {s : V n} (hs : ∀ i, s i ≠ 0) {u : V n}
    (h : ∀ v, form s u v = 0) : u = 0 := by
  ext i
  have hi := h (Pi.single i 1)
  unfold form at hi
  rw [Finset.sum_eq_single i] at hi
  · simp only [Pi.single_eq_same, mul_one] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hs i)
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

private lemma form_polar {n : ℕ} (s u v : V n) :
    form s u v = (form s u u + form s v v - form s (u - v) (u - v)) / 2 := by
  rw [form_sub_left, form_sub_right, form_sub_right, form_symm s v u]
  ring

private lemma hasDerivAt_form {n : ℕ} (s : V n) {α β : ℝ → V n} {α' β' : V n} {t : ℝ}
    (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) :
    HasDerivAt (fun τ => form s (α τ) (β τ)) (form s α' (β t) + form s (α t) β') t := by
  have hcoord : ∀ i : Fin n,
      HasDerivAt (fun τ => s i * α τ i * β τ i)
        (s i * α' i * β t i + s i * α t i * β' i) t := by
    intro i
    have h1 : HasDerivAt (fun τ => s i * α τ i) (s i * α' i) t :=
      (hasDerivAt_pi.mp hα i).const_mul (s i)
    have h2 : HasDerivAt (fun τ => β τ i) (β' i) t := hasDerivAt_pi.mp hβ i
    exact h1.mul h2
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hcoord i
  simpa only [form, Finset.sum_add_distrib] using hsum

private lemma linearEquiv_of_preservesForm {n : ℕ} {s : V n} (hs : ∀ i, s i ≠ 0)
    (L : V n →ₗ[ℝ] V n) (hL : ∀ u v, form s (L u) (L v) = form s u v) :
    ∃ A : V n ≃ₗ[ℝ] V n, (∀ v, A v = L v) ∧ preservesForm s A := by
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply form_nondeg hs
    intro v
    rw [← hL u v, hu, form_zero_left]
  have hbij : Function.Bijective L :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun _ => rfl, hL⟩

/-! ### Part 1: Flat-space affine orthogonal group -/

private lemma flat_isometry {n : ℕ} (s : V n) (f : V n → V n)
    (hs : ∀ i, s i ≠ 0) (hbij : Function.Bijective f) :
    (∀ x y, form s (f x - f y) (f x - f y) = form s (x - y) (x - y)) ↔
      ∃! A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ ∀ x, f x = A x + f 0 := by
  constructor
  · intro hdist
    let g : V n → V n := fun x => f x - f 0
    have hgsurj : Function.Surjective g := fun y => by
      obtain ⟨x, hx⟩ := hbij.2 (y + f 0)
      exact ⟨x, by simp [g, hx]⟩
    have hg_sq : ∀ x, form s (g x) (g x) = form s x x := by
      intro x
      simpa [g] using hdist x 0
    have hg_diff : ∀ x y, form s (g x - g y) (g x - g y) = form s (x - y) (x - y) := by
      intro x y
      have hsub : g x - g y = f x - f y := by simp [g]
      rw [hsub]
      exact hdist x y
    have hg_bilin : ∀ x y, form s (g x) (g y) = form s x y := by
      intro x y
      rw [form_polar s (g x) (g y), form_polar s x y, hg_sq, hg_sq, hg_diff]
    have hg_add : ∀ x y, g (x + y) = g x + g y := by
      intro x y
      have h0 : g (x + y) - (g x + g y) = 0 := by
        apply form_nondeg hs
        intro z
        obtain ⟨w, rfl⟩ := hgsurj z
        rw [form_sub_left, form_add_left, hg_bilin, hg_bilin, hg_bilin, form_add_left]
        ring
      exact sub_eq_zero.mp h0
    have hg_smul : ∀ (a : ℝ) (x : V n), g (a • x) = a • g x := by
      intro a x
      have h0 : g (a • x) - a • g x = 0 := by
        apply form_nondeg hs
        intro z
        obtain ⟨w, rfl⟩ := hgsurj z
        rw [form_sub_left, form_smul_left, hg_bilin, hg_bilin, form_smul_left]
        ring
      exact sub_eq_zero.mp h0
    let L : V n →ₗ[ℝ] V n :=
      { toFun := g
        map_add' := hg_add
        map_smul' := hg_smul }
    obtain ⟨A, hA_eq, hA_pres⟩ := linearEquiv_of_preservesForm hs L hg_bilin
    refine ⟨A, ⟨hA_pres, fun x => by simp [hA_eq x, L, g]⟩, ?_⟩
    rintro B ⟨_, hB⟩
    apply LinearEquiv.ext
    intro x
    have h1 : B x + f 0 = A x + f 0 := by rw [← hB x, hA_eq x]; simp [L, g]
    exact add_right_cancel h1
  · rintro ⟨A, ⟨hA, hf⟩, _⟩ x y
    rw [hf x, hf y, add_sub_add_right_eq_sub, ← map_sub]
    exact hA (x - y) (x - y)

/-! ### Part 2a: Witt transitivity via explicit reflections -/

private noncomputable def reflectLin {n : ℕ} (s a : V n) : V n →ₗ[ℝ] V n where
  toFun v := v - (2 * form s v a / form s a a) • a
  map_add' u v := by
    rw [form_add_left]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' r u := by
    rw [form_smul_left]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma reflectLin_preservesForm {n : ℕ} (s a : V n) (ha : form s a a ≠ 0) :
    ∀ u v, form s (reflectLin s a u) (reflectLin s a v) = form s u v := by
  intro u v
  simp only [reflectLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [form_sub_left, form_sub_right, form_sub_right,
      form_smul_left, form_smul_left, form_smul_right, form_smul_right,
      form_symm s a v]
  field_simp
  ring

private lemma quadric_transitive {n : ℕ} {s : V n} {c : ℝ}
    (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0)
    {x y : V n} (hx : x ∈ quadric s c) (hy : y ∈ quadric s c) :
    ∃ A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ A x = y := by
  change form s x x = c at hx
  change form s y y = c at hy
  by_cases hsub : form s (x - y) (x - y) ≠ 0
  · obtain ⟨A, hA_eq, hA_pres⟩ :=
      linearEquiv_of_preservesForm hs (reflectLin s (x - y)) (reflectLin_preservesForm s (x - y) hsub)
    refine ⟨A, hA_pres, ?_⟩
    rw [hA_eq]
    simp only [reflectLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hcoeff : 2 * form s x (x - y) / form s (x - y) (x - y) = 1 := by
      have hnum : 2 * form s x (x - y) = form s (x - y) (x - y) := by
        rw [form_sub_left, form_sub_right, form_sub_right, form_symm s y x, hx, hy]
        ring
      rw [hnum, div_self hsub]
    rw [hcoeff, one_smul, sub_sub_cancel]
  · push Not at hsub
    have hadd : form s (x + y) (x + y) ≠ 0 := by
      have hpar : form s (x + y) (x + y) + form s (x - y) (x - y) = 4 * c := by
        rw [form_add_left, form_add_right, form_add_right,
            form_sub_left, form_sub_right, form_sub_right, hx, hy]
        ring
      rw [hsub, add_zero] at hpar
      rw [hpar]
      exact mul_ne_zero (by norm_num) hc
    let L : V n →ₗ[ℝ] V n := -(reflectLin s (x + y))
    have hL_pres : ∀ u v, form s (L u) (L v) = form s u v := by
      intro u v
      simp only [L, LinearMap.neg_apply, form_neg_left, form_neg_right, neg_neg]
      exact reflectLin_preservesForm s (x + y) hadd u v
    obtain ⟨A, hA_eq, hA_pres⟩ := linearEquiv_of_preservesForm hs L hL_pres
    refine ⟨A, hA_pres, ?_⟩
    rw [hA_eq]
    simp only [L, LinearMap.neg_apply, reflectLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hcoeff : 2 * form s x (x + y) / form s (x + y) (x + y) = 1 := by
      have hnum : 2 * form s x (x + y) = form s (x + y) (x + y) := by
        rw [form_add_left, form_add_right, form_add_right, form_symm s y x, hx, hy]
        ring
      rw [hnum, div_self hadd]
    rw [hcoeff, one_smul]
    abel

/-! ### Part 2c: Smooth curves on `quadric s c`, frame map `A(x)`, Koszul rigidity -/

private lemma quadric_curve {n : ℕ} {s : V n} {c : ℝ} (hc : c ≠ 0)
    {x u : V n} (hx : x ∈ quadric s c) (hu : form s x u = 0) :
    let γ : ℝ → V n := fun t => (Real.sqrt (1 + t ^ 2 * (form s u u / c)))⁻¹ • (x + t • u)
    γ 0 = x ∧ HasDerivAt γ u 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ quadric s c := by
  change form s x x = c at hx
  set k : ℝ := form s u u / c
  let φ : ℝ → ℝ := fun t => 1 + t ^ 2 * k
  let γ : ℝ → V n := fun t => (Real.sqrt (φ t))⁻¹ • (x + t • u)
  have hγ0 : γ 0 = x := by simp [γ, φ]
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < φ t :=
    hφ_cont.continuousAt.eventually (by rw [hφ0]; exact Ioi_mem_nhds zero_lt_one)
  have hmem_ev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ quadric s c := by
    filter_upwards [hφ_pos_ev] with t ht
    change form s (γ t) (γ t) = c
    simp only [γ, form_smul_left, form_smul_right]
    have hsq : (Real.sqrt (φ t))⁻¹ * ((Real.sqrt (φ t))⁻¹ * form s (x + t • u) (x + t • u)) =
        (φ t)⁻¹ * form s (x + t • u) (x + t • u) := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (le_of_lt ht)]
    rw [hsq]
    have hexp : form s (x + t • u) (x + t • u) = c * φ t := by
      rw [form_add_left, form_add_right, form_add_right,
          form_smul_left, form_smul_right, form_smul_left, form_smul_right,
          form_symm s u x, hx, hu]
      simp only [φ, k]
      field_simp
      ring
    rw [hexp]
    have hφne : φ t ≠ 0 := ne_of_gt ht
    field_simp
  have hderiv : HasDerivAt γ u 0 := by
    have hφ' : HasDerivAt φ 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      simpa [φ] using (h1.mul_const k).const_add 1
    have hsqrt := (Real.hasDerivAt_sqrt (by rw [hφ0]; norm_num)).comp (0 : ℝ) hφ'
    have hinv := hsqrt.inv (by simp [hφ0])
    have hlin : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hprod := hinv.smul hlin
    exact hprod.congr_deriv (by simp [φ])
  exact ⟨hγ0, hderiv, hmem_ev⟩

private lemma quadric_unique_linear {n : ℕ} {s : V n} {c : ℝ} (hc : c ≠ 0)
    {x₀ : V n} (hx₀ : x₀ ∈ quadric s c) {A B : V n →ₗ[ℝ] V n}
    (hAB : ∀ x ∈ quadric s c, A x = B x) : A = B := by
  change form s x₀ x₀ = c at hx₀
  apply LinearMap.ext
  intro v
  let α : ℝ := form s x₀ v / c
  let u : V n := v - α • x₀
  have hu : form s x₀ u = 0 := by
    simp only [u, α, form_sub_right, form_smul_right, hx₀]
    field_simp
    ring
  have hv : v = α • x₀ + u := by simp [u]
  obtain ⟨_, _, hmem_ev⟩ := quadric_curve hc hx₀ hu
  have hpos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + t ^ 2 * (form s u u / c) := by
    have hc' : Continuous fun t : ℝ => 1 + t ^ 2 * (form s u u / c) := by fun_prop
    exact hc'.continuousAt.eventually (by norm_num; exact Ioi_mem_nhds zero_lt_one)
  have hboth := hmem_ev.and hpos_ev
  rw [Metric.eventually_nhds_iff] at hboth
  obtain ⟨δ, hδ, hball⟩ := hboth
  have ht0 : 0 < δ / 2 := half_pos hδ
  have htdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    linarith
  obtain ⟨hγ_mem, hφ_pos⟩ := hball htdist
  set sc : ℝ := (Real.sqrt (1 + (δ / 2) ^ 2 * (form s u u / c)))⁻¹
  have hsc_ne : sc ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hφ_pos))
  have hEq : A (sc • (x₀ + (δ / 2) • u)) = B (sc • (x₀ + (δ / 2) • u)) := hAB _ hγ_mem
  rw [map_smul, map_smul] at hEq
  have hEq1 : A (x₀ + (δ / 2) • u) = B (x₀ + (δ / 2) • u) := smul_right_injective (V n) hsc_ne hEq
  rw [map_add, map_add, map_smul, map_smul, hAB x₀ hx₀] at hEq1
  have hEq2 : (δ / 2) • A u = (δ / 2) • B u := add_left_cancel hEq1
  have hAu : A u = B u := smul_right_injective (V n) (ne_of_gt ht0) hEq2
  have hAx0 : A x₀ = B x₀ := hAB x₀ hx₀
  rw [hv, map_add, map_add, map_smul, map_smul, hAx0, hAu]

private lemma fderiv_eq_of_eqOn_quadric {n : ℕ} {s : V n} {c : ℝ} (hc : c ≠ 0)
    {f : V n → V n} (hf : ContDiff ℝ ⊤ f) {A : V n →ₗ[ℝ] V n}
    (hEq : ∀ x ∈ quadric s c, f x = A x)
    {x u : V n} (hx : x ∈ quadric s c) (hu : form s x u = 0) :
    fderiv ℝ f x u = A u := by
  obtain ⟨hγ0, hγ', hmem_ev⟩ := quadric_curve hc hx hu
  set γ : ℝ → V n := fun t => (Real.sqrt (1 + t ^ 2 * (form s u u / c)))⁻¹ • (x + t • u)
  have hf_deriv : HasDerivAt (fun t => f (γ t)) (fderiv ℝ f x u) 0 := by
    have h1 := (hf.differentiable (by simp) x).hasFDerivAt
    exact h1.comp_hasDerivAt_of_eq 0 hγ' hγ0.symm
  let hA_cont : V n →L[ℝ] V n := A.toContinuousLinearMap
  have hA_deriv := hA_cont.hasFDerivAt.comp_hasDerivAt 0 hγ'
  have hev_eq : (fun t => f (γ t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => hA_cont (γ t)) :=
    hmem_ev.mono fun t ht => hEq (γ t) ht
  exact (hf_deriv.congr_of_eventuallyEq hev_eq.symm).unique hA_deriv

private lemma fderiv_orthog {n : ℕ} {s : V n} {c : ℝ} (hc : c ≠ 0)
    {f : V n → V n} (hf : ContDiff ℝ ⊤ f) (hmap : MapsTo f (quadric s c) (quadric s c))
    {x u : V n} (hx : x ∈ quadric s c) (hu : form s x u = 0) :
    form s (f x) (fderiv ℝ f x u) = 0 := by
  obtain ⟨hγ0, hγ', hmem_ev⟩ := quadric_curve hc hx hu
  set γ : ℝ → V n := fun t => (Real.sqrt (1 + t ^ 2 * (form s u u / c)))⁻¹ • (x + t • u)
  have hfγ : HasDerivAt (fun t => f (γ t)) (fderiv ℝ f x u) 0 :=
    ((hf.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hγ' hγ0.symm
  have hform_d : HasDerivAt (fun t => form s (f (γ t)) (f (γ t)))
      (form s (fderiv ℝ f x u) (f x) + form s (f x) (fderiv ℝ f x u)) 0 := by
    simpa [hγ0] using hasDerivAt_form s hfγ hfγ
  have hev_const : (fun t => form s (f (γ t)) (f (γ t))) =ᶠ[𝓝 (0 : ℝ)] fun _ => c :=
    hmem_ev.mono fun t ht => hmap ht
  have hzero : HasDerivAt (fun t => form s (f (γ t)) (f (γ t))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq hev_const
  have heq := hform_d.unique hzero
  rw [form_symm s (fderiv ℝ f x u) (f x)] at heq
  linarith

/-- The ambient linear isometry `A(x)` induced by `f` at a point `x ∈ quadric s c`. -/
private noncomputable def frameFun {n : ℕ} (s : V n) (c : ℝ) (f : V n → V n) (x v : V n) : V n :=
  (form s x v / c) • f x + fderiv ℝ f x (v - (form s x v / c) • x)

private noncomputable def frameLin {n : ℕ} (s : V n) (c : ℝ) (f : V n → V n) (x : V n) :
    V n →ₗ[ℝ] V n where
  toFun v := frameFun s c f x v
  map_add' u v := by
    simp only [frameFun, form_add_right, add_div, add_smul]
    have hsub : u + v - ((form s x u / c) • x + (form s x v / c) • x) =
        (u - (form s x u / c) • x) + (v - (form s x v / c) • x) := by abel
    rw [hsub, map_add]
    abel
  map_smul' r u := by
    simp only [frameFun, form_smul_right, mul_div_assoc, mul_smul, RingHom.id_apply]
    have hsub : r • u - r • (form s x u / c) • x = r • (u - (form s x u / c) • x) := by
      rw [smul_sub]
    rw [hsub, map_smul, smul_add]

private lemma frameFun_self {n : ℕ} {s : V n} {c : ℝ} (hc : c ≠ 0) (f : V n → V n)
    {x : V n} (hx : x ∈ quadric s c) : frameFun s c f x x = f x := by
  change form s x x = c at hx
  simp [frameFun, hx, div_self hc]

private lemma frameFun_orthog {n : ℕ} (s : V n) (c : ℝ) (f : V n → V n)
    {x u : V n} (hu : form s x u = 0) : frameFun s c f x u = fderiv ℝ f x u := by
  simp [frameFun, hu]

private lemma frameFun_preservesForm {n : ℕ} {s : V n} {c : ℝ} (hc : c ≠ 0)
    {f : V n → V n} (hf : ContDiff ℝ ⊤ f) (hmap : MapsTo f (quadric s c) (quadric s c))
    (hiso : preservesTangentMetric s c f) {x : V n} (hx : x ∈ quadric s c) :
    ∀ u v, form s (frameFun s c f x u) (frameFun s c f x v) = form s u v := by
  intro u v
  change form s x x = c at hx
  have hfx : form s (f x) (f x) = c := hmap hx
  set α : ℝ := form s x u / c
  set β : ℝ := form s x v / c
  set u' : V n := u - α • x
  set v' : V n := v - β • x
  have hu' : form s x u' = 0 := by
    simp only [u', α, form_sub_right, form_smul_right, hx]; field_simp; ring
  have hv' : form s x v' = 0 := by
    simp only [v', β, form_sub_right, form_smul_right, hx]; field_simp; ring
  have hfu' : form s (f x) (fderiv ℝ f x u') = 0 := fderiv_orthog hc hf hmap hx hu'
  have hfv' : form s (f x) (fderiv ℝ f x v') = 0 := fderiv_orthog hc hf hmap hx hv'
  have hiso' : form s (fderiv ℝ f x u') (fderiv ℝ f x v') = form s u' v' :=
    hiso x hx u' v' hu' hv'
  simp only [frameFun]
  change form s (α • f x + fderiv ℝ f x u') (β • f x + fderiv ℝ f x v') = form s u v
  rw [form_add_left, form_add_right, form_add_right,
      form_smul_left, form_smul_right, form_smul_left, form_smul_right,
      form_symm s (fderiv ℝ f x u') (f x), hfx, hfu', hfv', hiso']
  have huv : form s u v = α * β * c + form s u' v' := by
    have hu_eq : u = α • x + u' := by simp [u']
    have hv_eq : v = β • x + v' := by simp [v']
    conv_lhs => rw [hu_eq, hv_eq]
    rw [form_add_left, form_add_right, form_add_right,
        form_smul_left, form_smul_right, form_smul_left, form_smul_right,
        form_symm s u' x, hx, hu', hv']
    ring
  rw [huv]
  ring

/-- The directional derivative of `x ↦ frameFun s c f x v` in direction `u`. -/
private noncomputable def frameDeriv {n : ℕ} (s : V n) (c : ℝ) (f : V n → V n) (x u v : V n) : V n :=
  (form s u v / c) • f x +
    fderiv ℝ (fderiv ℝ f) x u (v - (form s x v / c) • x) -
    (form s u v / c) • fderiv ℝ f x x

private lemma hasDerivAt_frameFun {n : ℕ} (s : V n) (c : ℝ) {f : V n → V n}
    (hf : ContDiff ℝ ⊤ f) {γ : ℝ → V n} {γ' : V n} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (v : V n) :
    HasDerivAt (fun τ => frameFun s c f (γ τ) v) (frameDeriv s c f (γ t) γ' v) t := by
  have hsc : HasDerivAt (fun τ => form s (γ τ) v / c) (form s γ' v / c) t := by
    have h1 := hasDerivAt_form s hγ (hasDerivAt_const t v)
    simpa [form_zero_right] using h1.div_const c
  have hfγ : HasDerivAt (fun τ => f (γ τ)) (fderiv ℝ f (γ t) γ') t :=
    ((hf.differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t hγ
  have hterm1 := hsc.smul hfγ
  have hDfγ : HasDerivAt (fun τ => fderiv ℝ f (γ τ))
      (fderiv ℝ (fderiv ℝ f) (γ t) γ') t :=
    (((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t hγ
  have harg := (hasDerivAt_const t v).sub (hsc.smul hγ)
  have hterm2 := hDfγ.clm_apply harg
  have htot := hterm1.add hterm2
  refine htot.congr_deriv ?_
  change (form s (γ t) v / c) • fderiv ℝ f (γ t) γ' + (form s γ' v / c) • f (γ t) +
      (fderiv ℝ (fderiv ℝ f) (γ t) γ' (v - (form s (γ t) v / c) • γ t) +
        fderiv ℝ f (γ t) (0 - ((form s (γ t) v / c) • γ' + (form s γ' v / c) • γ t))) =
    frameDeriv s c f (γ t) γ' v
  simp only [frameDeriv, zero_sub, map_neg, map_add, map_smul]
  abel

private lemma frameDeriv_eq_zero {n : ℕ} {s : V n} {c : ℝ}
    (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0) {f : V n → V n}
    (hf : ContDiff ℝ ⊤ f) (hmap : MapsTo f (quadric s c) (quadric s c))
    (hiso : preservesTangentMetric s c f)
    {x u : V n} (hx : x ∈ quadric s c) (hu : form s x u = 0) (v : V n) :
    frameDeriv s c f x u v = 0 := by
  change form s x x = c at hx
  have hskew : ∀ u₁ v₁ w₁ : V n, form s x u₁ = 0 →
      form s (frameDeriv s c f x u₁ v₁) (frameFun s c f x w₁) +
        form s (frameFun s c f x v₁) (frameDeriv s c f x u₁ w₁) = 0 := by
    intro u₁ v₁ w₁ hu₁
    obtain ⟨hγ0, hγ', hmem_ev⟩ := quadric_curve hc hx hu₁
    set γ : ℝ → V n := fun t => (Real.sqrt (1 + t ^ 2 * (form s u₁ u₁ / c)))⁻¹ • (x + t • u₁)
    have hdv := hasDerivAt_frameFun s c hf hγ' v₁
    have hdw := hasDerivAt_frameFun s c hf hγ' w₁
    have hdform := hasDerivAt_form s hdv hdw
    rw [hγ0] at hdform
    have hev_const : (fun t => form s (frameFun s c f (γ t) v₁) (frameFun s c f (γ t) w₁))
        =ᶠ[𝓝 (0 : ℝ)] fun _ => form s v₁ w₁ :=
      hmem_ev.mono fun t ht => frameFun_preservesForm hc hf hmap hiso ht v₁ w₁
    have hzero : HasDerivAt (fun t => form s (frameFun s c f (γ t) v₁) (frameFun s c f (γ t) w₁)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (form s v₁ w₁)).congr_of_eventuallyEq hev_const
    exact hdform.unique hzero
  have hB_self : ∀ u₁ : V n, form s x u₁ = 0 → frameDeriv s c f x u₁ x = 0 := by
    intro u₁ hu₁
    simp only [frameDeriv, form_symm s u₁ x, hu₁, hx, div_self hc, one_smul, sub_self,
      zero_div, zero_smul, map_zero, add_zero, sub_zero]
  have hB_symm : ∀ u₁ v₁ : V n, form s x u₁ = 0 → form s x v₁ = 0 →
      frameDeriv s c f x u₁ v₁ = frameDeriv s c f x v₁ u₁ := by
    intro u₁ v₁ hu₁ hv₁
    simp only [frameDeriv, hu₁, hv₁, zero_div, zero_smul, sub_zero]
    rw [form_symm s u₁ v₁, hf.contDiffAt.isSymmSndFDerivAt (by simp)]
  have hB_orthog_zero : ∀ u₁ v₁ : V n, form s x u₁ = 0 → form s x v₁ = 0 →
      frameDeriv s c f x u₁ v₁ = 0 := by
    intro u₁ v₁ hu₁ hv₁
    let T : V n → V n → V n → ℝ := fun a b d =>
      form s (frameDeriv s c f x a b) (frameFun s c f x d)
    have hT_sym : ∀ a b d, form s x a = 0 → form s x b = 0 → T a b d = T b a d := by
      intro a b d ha hb
      simp only [T, hB_symm a b ha hb]
    have hT_skew : ∀ a b d, form s x a = 0 → T a b d = -T a d b := by
      intro a b d ha
      have h := hskew a b d ha
      simp only [T]
      rw [form_symm s (frameFun s c f x b) (frameDeriv s c f x a d)] at h
      linarith
    have hT_zero_orthog : ∀ w₁, form s x w₁ = 0 → T u₁ v₁ w₁ = 0 := by
      intro w₁ hw₁
      have h1 : T u₁ v₁ w₁ = T v₁ u₁ w₁ := hT_sym u₁ v₁ w₁ hu₁ hv₁
      have h2 : T v₁ u₁ w₁ = -T v₁ w₁ u₁ := hT_skew v₁ u₁ w₁ hv₁
      have h3 : T v₁ w₁ u₁ = T w₁ v₁ u₁ := hT_sym v₁ w₁ u₁ hv₁ hw₁
      have h4 : T w₁ v₁ u₁ = -T w₁ u₁ v₁ := hT_skew w₁ v₁ u₁ hw₁
      have h5 : T w₁ u₁ v₁ = T u₁ w₁ v₁ := hT_sym w₁ u₁ v₁ hw₁ hu₁
      have h6 : T u₁ w₁ v₁ = -T u₁ v₁ w₁ := hT_skew u₁ w₁ v₁ hu₁
      linarith
    have hT_zero_x : T u₁ v₁ x = 0 := by
      rw [hT_skew u₁ v₁ x hu₁]
      simp [T, hB_self u₁ hu₁, form_zero_left]
    obtain ⟨A, hA_eq, _⟩ :=
      linearEquiv_of_preservesForm hs (frameLin s c f x) (frameFun_preservesForm hc hf hmap hiso hx)
    apply form_nondeg hs
    intro z
    obtain ⟨w, rfl⟩ := A.surjective z
    rw [hA_eq]
    change form s (frameDeriv s c f x u₁ v₁) (frameFun s c f x w) = 0
    set β : ℝ := form s x w / c
    set w' : V n := w - β • x
    have hw' : form s x w' = 0 := by
      simp only [w', β, form_sub_right, form_smul_right, hx]; field_simp; ring
    have hw_eq : w = β • x + w' := by simp [w']
    have hlin : frameFun s c f x w = β • frameFun s c f x x + frameFun s c f x w' := by
      change frameLin s c f x w = β • frameLin s c f x x + frameLin s c f x w'
      rw [hw_eq, map_add, map_smul]
    rw [hlin, form_add_right, form_smul_right]
    change β * T u₁ v₁ x + T u₁ v₁ w' = 0
    rw [hT_zero_x, hT_zero_orthog w' hw']
    ring
  set β : ℝ := form s x v / c
  set v' : V n := v - β • x
  have hv' : form s x v' = 0 := by
    simp only [v', β, form_sub_right, form_smul_right, hx]; field_simp; ring
  have hv_eq : v = β • x + v' := by simp [v']
  have hB_eq : frameDeriv s c f x u v = frameDeriv s c f x u v' := by
    simp only [frameDeriv, hv', zero_div, zero_smul, sub_zero]
    have h1 : form s u v = form s u v' := by
      rw [hv_eq, form_add_right, form_smul_right, form_symm s u x, hu]
      ring
    rw [h1]
  rw [hB_eq]
  exact hB_orthog_zero u v' hu hv'

private lemma frameFun_locally_const {n : ℕ} {s : V n} {c : ℝ}
    (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0) {f : V n → V n}
    (hf : ContDiff ℝ ⊤ f) (hmap : MapsTo f (quadric s c) (quadric s c))
    (hiso : preservesTangentMetric s c f)
    {y : V n} (hy : y ∈ quadric s c) :
    ∃ U : Set (V n), IsOpen U ∧ y ∈ U ∧
      ∀ x ∈ U, x ∈ quadric s c → ∀ v, frameFun s c f x v = frameFun s c f y v := by
  change form s y y = c at hy
  let U : Set (V n) :=
    {x : V n | |2 * form s y (x - y) / c| + |form s (x - y) (x - y) / c| < 1 / 4}
  have hcont_form : ∀ w : V n, Continuous fun x : V n => form s w (x - y) := by
    intro w
    unfold form
    refine continuous_finset_sum _ fun i _ => ?_
    exact continuous_const.mul ((continuous_apply i).sub continuous_const)
  have hcont_sq : Continuous fun x : V n => form s (x - y) (x - y) := by
    unfold form
    refine continuous_finset_sum _ fun i _ => ?_
    exact (continuous_const.mul ((continuous_apply i).sub continuous_const)).mul
      ((continuous_apply i).sub continuous_const)
  have hU_open : IsOpen U := by
    have hcont : Continuous fun x : V n =>
        |2 * form s y (x - y) / c| + |form s (x - y) (x - y) / c| :=
      (((continuous_const.mul (hcont_form y)).div_const c).abs).add
        ((hcont_sq.div_const c).abs)
    exact isOpen_lt hcont continuous_const
  have hy_U : y ∈ U := by
    simp only [U, mem_setOf_eq, sub_self, form_zero_right, mul_zero, zero_div, abs_zero, add_zero]
    norm_num
  refine ⟨U, hU_open, hy_U, ?_⟩
  intro x hxU hxQ v
  change form s x x = c at hxQ
  let seg : ℝ → V n := fun t => y + t • (x - y)
  let φ : ℝ → ℝ := fun t => form s (seg t) (seg t) / c
  have hφ_eq : ∀ t : ℝ, φ t = 1 + t * (2 * form s y (x - y) / c) +
      t ^ 2 * (form s (x - y) (x - y) / c) := by
    intro t
    simp only [φ, seg, form_add_left, form_add_right, form_smul_left, form_smul_right,
      form_symm s (x - y) y, hy]
    field_simp
    ring
  have hφ_pos : ∀ t ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4), 0 < φ t := by
    intro t ht
    rw [hφ_eq t]
    have ht_abs : |t| ≤ 5 / 4 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have ht2_abs : t ^ 2 ≤ 2 := by
      have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      rw [this]; nlinarith [abs_nonneg t]
    set a := 2 * form s y (x - y) / c
    set b := form s (x - y) (x - y) / c
    have hab : |a| + |b| < 1 / 4 := hxU
    have h1 : |t * a| ≤ 2 * |a| := by
      rw [abs_mul]; nlinarith [abs_nonneg a]
    have h2 : |t ^ 2 * b| ≤ 2 * |b| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]; nlinarith [abs_nonneg b]
    have h1' : -(2 * |a|) ≤ t * a := by linarith [(abs_le.mp h1).1]
    have h2' : -(2 * |b|) ≤ t ^ 2 * b := by linarith [(abs_le.mp h2).1]
    linarith
  let γ : ℝ → V n := fun t => (Real.sqrt (φ t))⁻¹ • seg t
  have hγ_mem : ∀ t ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4), γ t ∈ quadric s c := by
    intro t ht
    have hpos := hφ_pos t ht
    change form s (γ t) (γ t) = c
    simp only [γ, form_smul_left, form_smul_right]
    have hsq : (Real.sqrt (φ t))⁻¹ * ((Real.sqrt (φ t))⁻¹ * form s (seg t) (seg t)) =
        (φ t)⁻¹ * form s (seg t) (seg t) := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (le_of_lt hpos)]
    rw [hsq]
    have hform_eq : form s (seg t) (seg t) = c * φ t := by
      simp only [φ]; field_simp
    rw [hform_eq]
    have hφne : φ t ≠ 0 := ne_of_gt hpos
    field_simp
  have hγ_deriv : ∀ t ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4),
      ∃ γ' : V n, HasDerivAt γ γ' t ∧ form s (γ t) γ' = 0 := by
    intro t ht
    have hpos := hφ_pos t ht
    have hseg : HasDerivAt seg (x - y) t := by
      simpa [seg] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have hφ' : HasDerivAt φ ((form s (x - y) (seg t) + form s (seg t) (x - y)) / c) t :=
      (hasDerivAt_form s hseg hseg).div_const c
    have hsqrt := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp t hφ'
    have hinv := hsqrt.inv (ne_of_gt (Real.sqrt_pos.mpr hpos))
    have hγ' := hinv.smul hseg
    refine ⟨_, hγ', ?_⟩
    have hd_form := hasDerivAt_form s hγ' hγ'
    have hev : (fun τ => form s (γ τ) (γ τ)) =ᶠ[𝓝 t] fun _ => c :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ => hγ_mem τ hτ
    have hd_zero : HasDerivAt (fun τ => form s (γ τ) (γ τ)) 0 t :=
      (hasDerivAt_const t c).congr_of_eventuallyEq hev
    have heq := hd_form.unique hd_zero
    change form s _ (γ t) + form s (γ t) _ = 0 at heq
    rw [form_symm s _ (γ t)] at heq
    linarith
  have hF_deriv_zero : ∀ t ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4),
      HasDerivAt (fun τ => frameFun s c f (γ τ) v) 0 t := by
    intro t ht
    obtain ⟨γ', hγ', horth⟩ := hγ_deriv t ht
    have h1 := hasDerivAt_frameFun s c hf hγ' v
    rwa [frameDeriv_eq_zero hs hc hf hmap hiso (hγ_mem t ht) horth v] at h1
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hF_deriv_zero t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hF_deriv_zero t ht).deriv)
    (show (1 : ℝ) ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4) by constructor <;> norm_num)
    (show (0 : ℝ) ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4) by constructor <;> norm_num)
  have hγ1 : γ 1 = x := by
    have hseg1 : seg 1 = x := by simp [seg]
    have hφ1 : φ 1 = 1 := by simp [φ, hseg1, hxQ, div_self hc]
    simp [γ, hseg1, hφ1]
  have hγ0 : γ 0 = y := by
    have hseg0 : seg 0 = y := by simp [seg]
    have hφ0 : φ 0 = 1 := by simp [φ, hseg0, hy, div_self hc]
    simp [γ, hseg0, hφ0]
  simpa [hγ1, hγ0] using hconst

private lemma quadric_rigidity {n : ℕ} {s : V n} {c : ℝ}
    (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0) (hconn : IsConnected (quadric s c))
    {f : V n → V n} (hf : ContDiff ℝ ⊤ f) (hmap : MapsTo f (quadric s c) (quadric s c)) :
    preservesTangentMetric s c f ↔
      ∃! A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ ∀ x ∈ quadric s c, f x = A x := by
  constructor
  · intro hiso
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    let S : Set (V n) := {x | x ∈ quadric s c ∧ ∀ v, frameFun s c f x v = frameFun s c f x₀ v}
    have hloc : ∀ y ∈ quadric s c, ∃ U : Set (V n), IsOpen U ∧ y ∈ U ∧
        ∀ x ∈ U, x ∈ quadric s c → ∀ v, frameFun s c f x v = frameFun s c f y v :=
      fun y hy => frameFun_locally_const hs hc hf hmap hiso hy
    choose U hU_open hyU hU_const using hloc
    let W₁ : Set (V n) := ⋃ (y : V n) (hy : y ∈ quadric s c) (_ : y ∈ S), U y hy
    let W₂ : Set (V n) := ⋃ (y : V n) (hy : y ∈ quadric s c) (_ : y ∉ S), U y hy
    have hW₁_open : IsOpen W₁ :=
      isOpen_iUnion fun y => isOpen_iUnion fun hy => isOpen_iUnion fun _ => hU_open y hy
    have hW₂_open : IsOpen W₂ :=
      isOpen_iUnion fun y => isOpen_iUnion fun hy => isOpen_iUnion fun _ => hU_open y hy
    have hcover : quadric s c ⊆ W₁ ∪ W₂ := by
      intro x hx
      by_cases hxS : x ∈ S
      · left; exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, mem_iUnion.mpr ⟨hxS, hyU x hx⟩⟩⟩
      · right; exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, mem_iUnion.mpr ⟨hxS, hyU x hx⟩⟩⟩
    have hdisj : (quadric s c ∩ (W₁ ∩ W₂)).Nonempty → False := by
      rintro ⟨x, hxQ, hx1, hx2⟩
      rw [mem_iUnion] at hx1; obtain ⟨y₁, hy₁⟩ := hx1
      rw [mem_iUnion] at hy₁; obtain ⟨hy₁Q, hy₁⟩ := hy₁
      rw [mem_iUnion] at hy₁; obtain ⟨hy₁S, hxU₁⟩ := hy₁
      rw [mem_iUnion] at hx2; obtain ⟨y₂, hy₂⟩ := hx2
      rw [mem_iUnion] at hy₂; obtain ⟨hy₂Q, hy₂⟩ := hy₂
      rw [mem_iUnion] at hy₂; obtain ⟨hy₂nS, hxU₂⟩ := hy₂
      apply hy₂nS
      refine ⟨hy₂Q, fun v => ?_⟩
      calc frameFun s c f y₂ v = frameFun s c f x v := (hU_const y₂ hy₂Q x hxU₂ hxQ v).symm
        _ = frameFun s c f y₁ v := hU_const y₁ hy₁Q x hxU₁ hxQ v
        _ = frameFun s c f x₀ v := hy₁S.2 v
    have hW₁_nonempty : (quadric s c ∩ W₁).Nonempty :=
      ⟨x₀, hx₀, mem_iUnion.mpr ⟨x₀, mem_iUnion.mpr ⟨hx₀, mem_iUnion.mpr ⟨⟨hx₀, fun _ => rfl⟩, hyU x₀ hx₀⟩⟩⟩⟩
    have hW₂_empty : ¬ (quadric s c ∩ W₂).Nonempty := by
      intro hne2
      exact hdisj (hconn.isPreconnected W₁ W₂ hW₁_open hW₂_open hcover hW₁_nonempty hne2)
    have hframe_all : ∀ x ∈ quadric s c, ∀ v, frameFun s c f x v = frameFun s c f x₀ v := by
      intro x hxQ v
      have hx_in_W₁ : x ∈ W₁ := by
        rcases hcover hxQ with h1 | h2
        · exact h1
        · exact absurd ⟨x, hxQ, h2⟩ hW₂_empty
      rw [mem_iUnion] at hx_in_W₁; obtain ⟨y, hy⟩ := hx_in_W₁
      rw [mem_iUnion] at hy; obtain ⟨hyQ, hy⟩ := hy
      rw [mem_iUnion] at hy; obtain ⟨hyS, hxU⟩ := hy
      rw [hU_const y hyQ x hxU hxQ v, hyS.2 v]
    obtain ⟨A, hA_eq, hA_pres⟩ :=
      linearEquiv_of_preservesForm hs (frameLin s c f x₀)
        (frameFun_preservesForm hc hf hmap hiso hx₀)
    refine ⟨A, ⟨hA_pres, fun x hx => ?_⟩, ?_⟩
    · rw [hA_eq]
      change f x = frameFun s c f x₀ x
      rw [← hframe_all x hx x, frameFun_self hc f hx]
    · rintro B ⟨_, hB⟩
      have hlin : (B : V n →ₗ[ℝ] V n) = (A : V n →ₗ[ℝ] V n) :=
        quadric_unique_linear hc hx₀ fun x hx => by
          change B x = A x
          rw [← hB x hx, hA_eq]
          change f x = frameFun s c f x₀ x
          rw [← hframe_all x hx x, frameFun_self hc f hx]
      apply LinearEquiv.ext
      intro x
      exact congrFun (congrArg (fun L : V n →ₗ[ℝ] V n => (L : V n → V n)) hlin) x
  · rintro ⟨A, ⟨hA_pres, hEq⟩, _⟩ x hx u v hu hv
    rw [fderiv_eq_of_eqOn_quadric hc hf (A := (A : V n →ₗ[ℝ] V n)) hEq hx hu,
        fderiv_eq_of_eqOn_quadric hc hf (A := (A : V n →ₗ[ℝ] V n)) hEq hx hv]
    exact hA_pres u v

end OMA.Mo342319Proof

theorem OMA.solution : type_of% @OMA.S_mo_342319.main := by
  refine ⟨?_, ?_⟩
  · intro n s f hs hbij
    exact OMA.Mo342319Proof.flat_isometry s f hs hbij
  · intro n s c hs hc
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy
      exact OMA.Mo342319Proof.quadric_transitive hs hc hx hy
    · intro x _ A B
      exact ⟨fun h => by rw [h, B.symm_apply_apply], fun h => by simpa using congrArg B h⟩
    · intro hconn f _ hf _ hmap _ _
      exact OMA.Mo342319Proof.quadric_rigidity hs hc hconn hf hmap
