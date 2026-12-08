import OMAStatements.S_mo_184908

-- Problem: What is known about the chromatic number for minimum-distance graphs in higher dimensions?
-- Upstream: formal-conjectures statements/mo-184908.lean:0 (declaration OMA.S_mo_184908.main)
-- Credit: @MatthewTomas

open scoped BigOperators RealInnerProductSpace

namespace OMA.Proof_mo_184908

open OMA.S_mo_184908

/-! ### Part 1: Upper bound from one-sided (hemisphere) kissing number -/

private lemma hemisphere_colorable_aux (d m : ℕ) (hd : 0 < d) (hH : BoundsHemisphere d m) :
    ∀ (n : ℕ) (x : Fin n → Point d), Separated x → (contactGraph x).Colorable (m + 1) := by
  intro n
  induction n with
  | zero =>
    intro x _
    exact ⟨SimpleGraph.Coloring.mk (fun i => Fin.elim0 i) (fun {a} => Fin.elim0 a)⟩
  | succ n ih =>
    classical
    intro x hx
    obtain ⟨i₀, _, hi₀max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
        (fun i => x i ⟨0, hd⟩) Finset.univ_nonempty
    let x' : Fin n → Point d := fun k => x (i₀.succAbove k)
    have hx' : Separated x' := fun k₁ k₂ hk =>
      hx _ _ (fun h => hk (i₀.succAbove_right_injective h))
    obtain ⟨c'⟩ := ih x' hx'
    let nbrs : Finset (Fin n) :=
      Finset.univ.filter (fun k => (contactGraph x).Adj i₀ (i₀.succAbove k))
    have hnbrs_le : nbrs.card ≤ m := by
      let e : Fin nbrs.card ≃ ↥nbrs := (Fintype.equivFinOfCardEq (Fintype.card_coe nbrs)).symm
      let y : Fin nbrs.card → Point d := fun t => x i₀ - x (i₀.succAbove (e t).1)
      let u : Point d := WithLp.toLp 2 (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ))
      have hu : u ≠ 0 := by
        intro h
        have h0 : u ⟨0, hd⟩ = 0 := by rw [h]; rfl
        have h1 : u ⟨0, hd⟩ = 1 := by simp [u]
        linarith
      have hy_sep : Separated y := by
        intro t₁ t₂ ht
        have hne : i₀.succAbove (e t₁).1 ≠ i₀.succAbove (e t₂).1 := by
          intro h
          have := i₀.succAbove_right_injective h
          exact ht (e.injective (Subtype.ext this))
        have hdist : dist (y t₁) (y t₂) =
            dist (x (i₀.succAbove (e t₁).1)) (x (i₀.succAbove (e t₂).1)) := by
          rw [dist_eq_norm, dist_eq_norm]
          have : y t₁ - y t₂ = -(x (i₀.succAbove (e t₁).1) - x (i₀.succAbove (e t₂).1)) := by
            simp [y, sub_eq_add_neg]; abel
          rw [this, norm_neg]
        rw [hdist]
        exact hx _ _ hne
      have hy_hemi : ∀ t, ‖y t‖ = 1 ∧ 0 ≤ ∑ j, u j * y t j := by
        intro t
        have hmem : (e t).1 ∈ nbrs := (e t).2
        have hadj : (contactGraph x).Adj i₀ (i₀.succAbove (e t).1) :=
          (Finset.mem_filter.mp hmem).2
        refine ⟨?_, ?_⟩
        · rw [← dist_eq_norm]
          exact hadj.2
        · have hsum : ∑ j : Fin d, u j * y t j = y t ⟨0, hd⟩ := by
            rw [Finset.sum_eq_single ⟨0, hd⟩]
            · simp [u]
            · intro j _ hj
              have : u j = 0 := by simp [u, Pi.single_eq_of_ne hj]
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum]
          change 0 ≤ x i₀ ⟨0, hd⟩ - x (i₀.succAbove (e t).1) ⟨0, hd⟩
          linarith [hi₀max (i₀.succAbove (e t).1) (Finset.mem_univ _)]
      exact hH nbrs.card y u hu hy_sep hy_hemi
    let used : Finset (Fin (m + 1)) := nbrs.image c'
    have hused_lt : used.card < Fintype.card (Fin (m + 1)) := by
      calc used.card ≤ nbrs.card := Finset.card_image_le
        _ ≤ m := hnbrs_le
        _ < m + 1 := Nat.lt_succ_self m
        _ = Fintype.card (Fin (m + 1)) := (Fintype.card_fin _).symm
    have hex_col : ∃ col₀ : Fin (m + 1), col₀ ∉ used := by
      by_contra h
      push_neg at h
      have hsub : (Finset.univ : Finset (Fin (m + 1))) ⊆ used := fun a _ => h a
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    obtain ⟨col₀, hcol₀⟩ := hex_col
    refine ⟨SimpleGraph.Coloring.mk (i₀.insertNth col₀ c') ?_⟩
    intro a b hab
    by_cases ha : a = i₀
    · subst ha
      have hb : b ≠ a := hab.1.symm
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hb
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      intro hEq
      apply hcol₀
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, hEq.symm⟩
    · by_cases hb : b = i₀
      · subst hb
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ha
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        intro hEq
        apply hcol₀
        exact Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (contactGraph x).symm.symm _ _ hab⟩, hEq⟩
      · obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq ha
        obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hb
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        have hab' : (contactGraph x').Adj k₁ k₂ :=
          ⟨fun h => hab.1 (congrArg i₀.succAbove h), hab.2⟩
        exact c'.valid hab'

/-! ### Part 2: Generalized quadrangle `Q(5, q)` spectral embedding -/

private structure GQData (E : Type) [Field E] [Fintype E] (q : ℕ) : Prop where
  hq2 : 2 ≤ q
  hcard : Fintype.card E = q ^ 2
  hadd : ∀ x y : E, (x + y) ^ q = x ^ q + y ^ q

section GQ

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] {q : ℕ}

private def conj (q : ℕ) (x : E) : E := x ^ q

private lemma conj_add (D : GQData E q) (x y : E) :
    conj q (x + y) = conj q x + conj q y := D.hadd x y

private lemma conj_mul (x y : E) : conj q (x * y) = conj q x * conj q y :=
  mul_pow x y q

private lemma conj_zero (D : GQData E q) : conj q (0 : E) = 0 :=
  zero_pow (by have := D.hq2; omega)

private lemma conj_one : conj q (1 : E) = 1 := one_pow _

private lemma conj_neg (D : GQData E q) (x : E) : conj q (-x) = -conj q x := by
  have h := conj_add D x (-x)
  rw [add_neg_cancel, conj_zero D] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma conj_sub (D : GQData E q) (x y : E) :
    conj q (x - y) = conj q x - conj q y := by
  rw [sub_eq_add_neg, conj_add D, conj_neg D, ← sub_eq_add_neg]

private lemma conj_inv (x : E) : conj q x⁻¹ = (conj q x)⁻¹ :=
  inv_pow x q

private lemma conj_conj (D : GQData E q) (x : E) : conj q (conj q x) = x := by
  unfold conj
  rw [← pow_mul, ← sq, ← D.hcard]
  exact FiniteField.pow_card x

private lemma conj_injective (D : GQData E q) : Function.Injective (conj (E := E) q) :=
  Function.LeftInverse.injective (conj_conj D)

private def KF (D : GQData E q) : Subfield E where
  carrier := {x : E | conj q x = x}
  mul_mem' {a b} ha hb := by
    change conj q (a * b) = a * b
    rw [conj_mul, ha, hb]
  one_mem' := conj_one
  add_mem' {a b} ha hb := by
    change conj q (a + b) = a + b
    rw [conj_add D, ha, hb]
  zero_mem' := conj_zero D
  neg_mem' {a} ha := by
    change conj q (-a) = -a
    rw [conj_neg D, ha]
  inv_mem' {a} ha := by
    change conj q a⁻¹ = a⁻¹
    rw [conj_inv, ha]

private instance instDecidableMemKF (D : GQData E q) : DecidablePred (· ∈ (KF D : Set E)) :=
  fun x => inferInstanceAs (Decidable (conj q x = x))

private instance instFintypeKF (D : GQData E q) : Fintype (KF D) :=
  Subtype.fintype (fun x : E => x ∈ (KF D : Set E))

private lemma poly_roots_le {R : Type*} [Field R] [DecidableEq R]
    (P : Polynomial R) (hP : P ≠ 0) (s : Finset R) (hs : ∀ x ∈ s, P.eval x = 0) :
    s.card ≤ P.natDegree := by
  have hsub : s ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hs x hx
  calc s.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P

private lemma card_KF (D : GQData E q) : Fintype.card (KF D) = q := by
  have hq2 : 2 ≤ q := D.hq2
  have hle : Fintype.card (KF D) ≤ q := by
    let P : Polynomial E := Polynomial.X ^ q - Polynomial.X
    have hdeg : P.natDegree = q := by
      dsimp only [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega),
        Polynomial.natDegree_X_pow]
    have hP0 : P ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
    let s : Finset E := Finset.univ.image (Subtype.val : KF D → E)
    have hscard : s.card = Fintype.card (KF D) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    rw [← hscard, ← hdeg]
    apply poly_roots_le P hP0
    intro x hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hx
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr hy
  have hge : q ≤ Fintype.card (KF D) := by
    let f : Eˣ → (KF D)ˣ := fun u =>
      Units.mk0 ⟨(u : E) ^ (q + 1), by
        change conj q ((u : E) ^ (q + 1)) = (u : E) ^ (q + 1)
        rw [pow_succ, conj_mul, show (u : E) ^ q = conj q (u : E) from rfl, conj_conj D, mul_comm]⟩ (by
          intro h
          have hval : (u : E) ^ (q + 1) = 0 := congrArg Subtype.val h
          exact u.ne_zero (eq_zero_of_pow_eq_zero hval))
    have hfiber : ∀ y : (KF D)ˣ,
        (Finset.univ.filter (fun u : Eˣ => f u = y)).card ≤ q + 1 := by
      intro y
      let P : Polynomial E := Polynomial.X ^ (q + 1) - Polynomial.C ((y : KF D) : E)
      have hdeg : P.natDegree = q + 1 := by
        dsimp only [P]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega),
          Polynomial.natDegree_X_pow]
      have hP0 : P ≠ 0 := by
        intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
      let s : Finset E :=
        (Finset.univ.filter (fun u : Eˣ => f u = y)).image Units.val
      have hscard : s.card = (Finset.univ.filter (fun u : Eˣ => f u = y)).card :=
        Finset.card_image_of_injective _ Units.val_injective
      rw [← hscard, ← hdeg]
      apply poly_roots_le P hP0
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have hfu : f u = y := (Finset.mem_filter.mp hu).2
      have hval : (u : E) ^ (q + 1) = ((y : KF D) : E) := by
        have := congrArg (fun z : (KF D)ˣ => ((z : KF D) : E)) hfu
        simpa [f] using this
      simp [P, hval]
    have hcard_mul : Fintype.card Eˣ ≤ Fintype.card (KF D)ˣ * (q + 1) := by
      calc Fintype.card Eˣ
          = (Finset.univ : Finset Eˣ).card := rfl
        _ = ∑ y : (KF D)ˣ, (Finset.univ.filter (fun u : Eˣ => f u = y)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext u; simp
            · intro a _ b _ hab
              exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hab (h1.symm.trans h2))
        _ ≤ ∑ _y : (KF D)ˣ, (q + 1) := Finset.sum_le_sum (fun y _ => hfiber y)
        _ = Fintype.card (KF D)ˣ * (q + 1) := by simp
    rw [Fintype.card_units, Fintype.card_units, D.hcard] at hcard_mul
    have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      ring
    rw [hfac] at hcard_mul
    have h1 : q - 1 ≤ Fintype.card (KF D) - 1 :=
      Nat.le_of_mul_le_mul_right hcard_mul (by omega)
    omega
  omega

private def tr (q : ℕ) (x : E) : E := x + conj q x

private lemma tr_mem_KF (D : GQData E q) (x : E) : tr q x ∈ KF D := by
  change conj q (x + conj q x) = x + conj q x
  rw [conj_add D, conj_conj D, add_comm]

private lemma tr_add (D : GQData E q) (x y : E) : tr q (x + y) = tr q x + tr q y := by
  simp only [tr, conj_add D]; ring

private lemma tr_zero (D : GQData E q) : tr q (0 : E) = 0 := by
  simp [tr, conj_zero D]

private lemma tr_sub (D : GQData E q) (x y : E) : tr q (x - y) = tr q x - tr q y := by
  simp only [tr, conj_sub D]; ring

private lemma tr_mul_KF (D : GQData E q) {c : E} (hc : c ∈ KF D) (x : E) :
    tr q (c * x) = c * tr q x := by
  simp only [tr, conj_mul]
  rw [show conj q c = c from hc]
  ring

private lemma tr_conj (D : GQData E q) (x : E) : tr q (conj q x) = tr q x := by
  simp only [tr, conj_conj D, add_comm]

private lemma exists_tr_ne_zero (D : GQData E q) : ∃ x : E, tr q x ≠ 0 := by
  by_contra h
  push_neg at h
  have hq2 : 2 ≤ q := D.hq2
  let P : Polynomial E := Polynomial.X ^ q + Polynomial.X
  have hdeg : P.natDegree = q := by
    dsimp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega),
      Polynomial.natDegree_X_pow]
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hle := poly_roots_le P hP0 Finset.univ (by
    intro x _
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    simpa [tr, conj, add_comm] using h x)
  rw [Finset.card_univ, D.hcard, hdeg] at hle
  nlinarith

private lemma tr_surjective (D : GQData E q) (y : E) (hy : y ∈ KF D) :
    ∃ x : E, tr q x = y := by
  obtain ⟨a, ha⟩ := exists_tr_ne_zero D
  have htra : tr q a ∈ KF D := tr_mem_KF D a
  have hmem : y * (tr q a)⁻¹ ∈ KF D := (KF D).mul_mem hy ((KF D).inv_mem htra)
  refine ⟨y * (tr q a)⁻¹ * a, ?_⟩
  rw [tr_mul_KF D hmem, mul_assoc, inv_mul_cancel₀ ha, mul_one]

private lemma card_tr_fiber (D : GQData E q) (y : E) (hy : y ∈ KF D) :
    (Finset.univ.filter (fun x : E => tr q x = y)).card = q := by
  have hq2 : 2 ≤ q := D.hq2
  have hsame : ∀ z : KF D,
      (Finset.univ.filter (fun x : E => tr q x = (z : E))).card =
      (Finset.univ.filter (fun x : E => tr q x = 0)).card := by
    intro z
    obtain ⟨x₀, hx₀⟩ := tr_surjective D z.1 z.2
    refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [tr_sub D, hx.2, hx₀, sub_self]⟩
    · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨w + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right w x₀⟩
      rw [tr_add D, hw.2, hx₀, zero_add]
  have htot : Fintype.card E =
      Fintype.card (KF D) * (Finset.univ.filter (fun x : E => tr q x = 0)).card := by
    calc Fintype.card E
        = (Finset.univ : Finset E).card := rfl
      _ = ∑ z : KF D, (Finset.univ.filter (fun x : E => tr q x = (z : E))).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x
            simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
            exact ⟨⟨tr q x, tr_mem_KF D x⟩, rfl⟩
          · intro a _ b _ hab
            exact Finset.disjoint_filter.mpr
              (fun _ _ h1 h2 => hab (Subtype.ext (h1.symm.trans h2)))
      _ = ∑ _z : KF D, (Finset.univ.filter (fun x : E => tr q x = 0)).card :=
          Finset.sum_congr rfl (fun z _ => hsame z)
      _ = _ := by simp
  rw [D.hcard, card_KF D] at htot
  have h0 : (Finset.univ.filter (fun x : E => tr q x = 0)).card = q := by
    have : q * q = q * (Finset.univ.filter (fun x : E => tr q x = 0)).card := by
      simpa [sq] using htot
    exact Nat.eq_of_mul_eq_mul_left (by omega) this.symm
  simpa [h0] using hsame ⟨y, hy⟩

private lemma card_tr_mul_conj_fiber (D : GQData E q) {a : E} (ha : a ≠ 0)
    (y : E) (hy : y ∈ KF D) :
    (Finset.univ.filter (fun x : E => tr q (a * conj q x) = y)).card = q := by
  trans (Finset.univ.filter (fun x : E => tr q x = y)).card
  swap; · exact card_tr_fiber D y hy
  refine Finset.card_bij (fun x _ => a * conj q x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2⟩
  · intro x₁ _ x₂ _ h
    exact conj_injective D (mul_left_cancel₀ ha h)
  · intro z hz
    rw [Finset.mem_filter] at hz
    refine ⟨conj q (a⁻¹ * z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [conj_conj D, mul_inv_cancel_left₀ ha]; exact hz.2
    · rw [conj_conj D, mul_inv_cancel_left₀ ha]

private lemma card_tr_pair_eq (D : GQData E q) {u v : E}
    (hu : u ≠ 0) (hv : ∀ c : KF D, v ≠ (c : E) * u)
    (y₁ y₂ : E) (hy₁ : y₁ ∈ KF D) (hy₂ : y₂ ∈ KF D) :
    (Finset.univ.filter (fun x : E => tr q (u * conj q x) = y₁ ∧ tr q (v * conj q x) = y₂)).card = 1 := by
  let φ : E → KF D × KF D := fun x =>
    (⟨tr q (u * conj q x), tr_mem_KF D _⟩, ⟨tr q (v * conj q x), tr_mem_KF D _⟩)
  have hspan : ∀ w : E, ∃ a b : KF D, (a : E) * u + (b : E) * v = w := by
    let ψ : KF D × KF D → E := fun ab => (ab.1 : E) * u + (ab.2 : E) * v
    have hψ_inj : Function.Injective ψ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [ψ] at h
      have hdiff : ((a₁ : E) - a₂) * u + ((b₁ : E) - b₂) * v = 0 := by
        linear_combination h
      by_cases hb : b₁ = b₂
      · subst hb
        have : ((a₁ : E) - a₂) * u = 0 := by simpa using hdiff
        have ha : (a₁ : E) = a₂ := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hu)
        exact Prod.ext (Subtype.ext ha) rfl
      · exfalso
        have hbd : ((b₁ : E) - b₂) ≠ 0 := fun h0 => hb (Subtype.ext (sub_eq_zero.mp h0))
        let c : KF D := ⟨-((a₁ : E) - a₂) * ((b₁ : E) - b₂)⁻¹,
          (KF D).mul_mem ((KF D).neg_mem ((KF D).sub_mem a₁.2 a₂.2))
            ((KF D).inv_mem ((KF D).sub_mem b₁.2 b₂.2))⟩
        apply hv c
        have : ((b₁ : E) - b₂) * v = -(((a₁ : E) - a₂) * u) :=
          eq_neg_of_add_eq_zero_right hdiff
        calc v = ((b₁ : E) - b₂)⁻¹ * (((b₁ : E) - b₂) * v) := by
                rw [inv_mul_cancel_left₀ hbd]
          _ = ((b₁ : E) - b₂)⁻¹ * -(((a₁ : E) - a₂) * u) := by rw [this]
          _ = (c : E) * u := by simp [c]; ring
    have hcard : Fintype.card (KF D × KF D) = Fintype.card E := by
      rw [Fintype.card_prod, card_KF D, D.hcard, sq]
    have hψ_surj : Function.Surjective ψ :=
      ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard⟩).2
    intro w
    obtain ⟨⟨a, b⟩, hab⟩ := hψ_surj w
    exact ⟨a, b, hab⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ h
    have h1 : tr q (u * conj q (x₁ - x₂)) = 0 := by
      rw [conj_sub D, mul_sub, tr_sub D]
      exact sub_eq_zero.mpr (congrArg (fun z => (z.1 : E)) h)
    have h2 : tr q (v * conj q (x₁ - x₂)) = 0 := by
      rw [conj_sub D, mul_sub, tr_sub D]
      exact sub_eq_zero.mpr (congrArg (fun z => (z.2 : E)) h)
    have hall : ∀ w : E, tr q (w * conj q (x₁ - x₂)) = 0 := by
      intro w
      obtain ⟨a, b, rfl⟩ := hspan w
      rw [add_mul, tr_add D, mul_assoc, mul_assoc, tr_mul_KF D a.2, tr_mul_KF D b.2, h1, h2]
      ring
    by_contra hne
    have hcx : conj q (x₁ - x₂) ≠ 0 := by
      intro h0
      apply hne
      have := congrArg (conj (E := E) q) h0
      rw [conj_conj D, conj_zero D] at this
      exact sub_eq_zero.mp this
    obtain ⟨z, hz⟩ := exists_tr_ne_zero D
    have := hall (z * (conj q (x₁ - x₂))⁻¹)
    rw [mul_assoc, inv_mul_cancel₀ hcx, mul_one] at this
    exact hz this
  have hcard : Fintype.card E = Fintype.card (KF D × KF D) := by
    rw [Fintype.card_prod, card_KF D, D.hcard, sq]
  have hφ_bij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩
  obtain ⟨x₀, hx₀⟩ := hφ_bij.2 (⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩)
  have hfilt : Finset.univ.filter (fun x : E => tr q (u * conj q x) = y₁ ∧ tr q (v * conj q x) = y₂)
      = {x₀} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨h1, h2⟩
      apply hφ_bij.1
      rw [hx₀]
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · rintro rfl
      exact ⟨congrArg (fun z => (z.1 : E)) hx₀, congrArg (fun z => (z.2 : E)) hx₀⟩
  rw [hfilt, Finset.card_singleton]

/-! #### Hermitian geometry on `E³` -/

private abbrev Vec (E : Type) := Fin 3 → E

private def H (q : ℕ) (u v : Vec E) : E :=
  u 0 * conj q (v 1) + u 1 * conj q (v 0) + u 2 * conj q (v 2)

private def Q (q : ℕ) (u : Vec E) : E := H q u u

private lemma H_conj (D : GQData E q) (u v : Vec E) :
    conj q (H q u v) = H q v u := by
  simp only [H, conj_add D, conj_mul, conj_conj D]
  ring

private lemma Q_add (D : GQData E q) (u v : Vec E) :
    Q q (u + v) = Q q u + Q q v + tr q (H q u v) := by
  unfold Q H tr
  simp only [Pi.add_apply, conj_add D, conj_mul, conj_conj D]
  ring

private lemma H_smul_left (c : E) (u v : Vec E) :
    H q (fun i => c * u i) v = c * H q u v := by
  simp only [H]; ring

private lemma H_smul_right (c : E) (u v : Vec E) :
    H q u (fun i => c * v i) = conj q c * H q u v := by
  simp only [H, conj_mul]; ring

private lemma Q_smul (c : E) (u : Vec E) :
    Q q (fun i => c * u i) = c * conj q c * Q q u := by
  simp only [Q, H_smul_left, H_smul_right]; ring

private lemma H_add_left (u₁ u₂ v : Vec E) :
    H q (u₁ + u₂) v = H q u₁ v + H q u₂ v := by
  simp only [H, Pi.add_apply]; ring

private lemma H_add_right (D : GQData E q) (u v₁ v₂ : Vec E) :
    H q u (v₁ + v₂) = H q u v₁ + H q u v₂ := by
  simp only [H, Pi.add_apply, conj_add D]; ring

private abbrev IsoVec (E : Type) [Field E] (q : ℕ) := {u : Vec E // u ≠ 0 ∧ Q q u = 0}

private def KEquiv (D : GQData E q) (u v : IsoVec E q) : Prop :=
  ∃ c : (KF D)ˣ, v.1 = fun i => ((c : KF D) : E) * u.1 i

private def KSetoid (D : GQData E q) : Setoid (IsoVec E q) where
  r := KEquiv D
  iseqv := {
    refl := fun u => ⟨1, by ext i; simp⟩
    symm := fun {u v} ⟨c, hc⟩ => ⟨c⁻¹, by
      ext i
      rw [hc]
      have hmul : (((c⁻¹ : (KF D)ˣ) : KF D) : E) * (((c : (KF D)ˣ) : KF D) : E) = 1 := by
        exact_mod_cast Units.inv_mul c
      rw [← mul_assoc, hmul, one_mul]⟩
    trans := fun {u v w} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₂ * c₁, by
      ext i
      rw [h₂, h₁]
      have hmul : (((c₂ * c₁ : (KF D)ˣ) : KF D) : E) =
          (((c₂ : (KF D)ˣ) : KF D) : E) * (((c₁ : (KF D)ˣ) : KF D) : E) := rfl
      rw [hmul, mul_assoc]⟩
  }

private abbrev GQPt (D : GQData E q) := Quotient (KSetoid D)

private noncomputable instance instFintypeIsoVec : Fintype (IsoVec E q) := Fintype.ofFinite _
private noncomputable instance instFintypeGQPt (D : GQData E q) : Fintype (GQPt D) := Fintype.ofFinite _

private lemma tr_H_zero_of_KEquiv (D : GQData E q) {u₁ u₂ v₁ v₂ : IsoVec E q}
    (hu : KEquiv D u₁ u₂) (hv : KEquiv D v₁ v₂) :
    tr q (H q u₁.1 v₁.1) = 0 ↔ tr q (H q u₂.1 v₂.1) = 0 := by
  obtain ⟨c₁, hc₁⟩ := hu
  obtain ⟨c₂, hc₂⟩ := hv
  rw [hc₁, hc₂, H_smul_left, H_smul_right]
  have hc₂conj : conj q ((c₂ : KF D) : E) = ((c₂ : KF D) : E) := (c₂ : KF D).2
  rw [hc₂conj, ← mul_assoc, tr_mul_KF D ((KF D).mul_mem (c₁ : KF D).2 (c₂ : KF D).2)]
  have hne : ((c₁ : KF D) : E) * ((c₂ : KF D) : E) ≠ 0 := by
    apply mul_ne_zero
    · intro h; exact c₁.ne_zero (Subtype.ext h)
    · intro h; exact c₂.ne_zero (Subtype.ext h)
  simp [hne]

private def orthoRel (D : GQData E q) : GQPt D → GQPt D → Prop :=
  Quotient.lift₂ (fun u v => tr q (H q u.1 v.1) = 0)
    (fun _ _ _ _ hu hv => propext (tr_H_zero_of_KEquiv D hu hv))

private lemma orthoRel_symm (D : GQData E q) (x y : GQPt D) :
    orthoRel D x y → orthoRel D y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro u v h
  change tr q (H q v.1 u.1) = 0
  rw [← H_conj D, tr_conj D]
  exact h

private def gqGraph (D : GQData E q) : SimpleGraph (GQPt D) where
  Adj x y := x ≠ y ∧ orthoRel D x y
  symm.symm _ _ h := ⟨h.1.symm, orthoRel_symm D _ _ h.2⟩
  loopless.irrefl _ h := h.1 rfl

private noncomputable instance instDecidableAdjGQ (D : GQData E q) : DecidableRel (gqGraph D).Adj :=
  Classical.decRel _

/-! #### Counting bridge between `GQPt` and `IsoVec` -/

private lemma card_GQPt_filter_mul (D : GQData E q)
    (P : GQPt D → Prop) [DecidablePred P] [DecidablePred (fun u : IsoVec E q => P ⟦u⟧)] :
    (Finset.univ.filter P).card * (q - 1) =
      (Finset.univ.filter (fun u : IsoVec E q => P ⟦u⟧)).card := by
  classical
  have hfib : ∀ x : GQPt D,
      (Finset.univ.filter (fun u : IsoVec E q => (⟦u⟧ : GQPt D) = x)).card = q - 1 := by
    intro x
    refine Quotient.inductionOn x ?_
    intro u
    have hcardK : Fintype.card (KF D)ˣ = q - 1 := by
      rw [Fintype.card_units, card_KF D]
    rw [← hcardK]
    symm
    refine Finset.card_bij
      (fun (c : (KF D)ˣ) _ =>
        (⟨fun i => ((c : KF D) : E) * u.1 i, by
          refine ⟨?_, ?_⟩
          · intro h0
            apply u.2.1
            ext i
            have hi := congrFun h0 i
            have hc0 : ((c : KF D) : E) ≠ 0 := fun h => c.ne_zero (Subtype.ext h)
            exact (mul_eq_zero.mp hi).resolve_left hc0
          · rw [Q_smul, u.2.2, mul_zero]⟩ : IsoVec E q)) ?_ ?_ ?_
    · intro c _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Quotient.sound ⟨c⁻¹, by
        ext i
        have hmul : (((c⁻¹ : (KF D)ˣ) : KF D) : E) * (((c : (KF D)ˣ) : KF D) : E) = 1 := by
          exact_mod_cast Units.inv_mul c
        rw [← mul_assoc, hmul, one_mul]⟩⟩
    · intro c₁ _ c₂ _ h
      have hvec := congrArg Subtype.val h
      obtain ⟨i, hi⟩ : ∃ i, u.1 i ≠ 0 := by
        by_contra hall; push_neg at hall; exact u.2.1 (funext hall)
      have := mul_right_cancel₀ hi (congrFun hvec i)
      exact Units.ext (Subtype.ext this)
    · intro v hv
      rw [Finset.mem_filter] at hv
      have heq : KEquiv D u v := Quotient.exact hv.2.symm
      obtain ⟨c, hc⟩ := heq
      exact ⟨c, Finset.mem_univ _, Subtype.ext hc.symm⟩
  calc (Finset.univ.filter P).card * (q - 1)
      = ∑ x ∈ Finset.univ.filter P, (q - 1) := by simp
    _ = ∑ x ∈ Finset.univ.filter P,
          (Finset.univ.filter (fun u : IsoVec E q => (⟦u⟧ : GQPt D) = x)).card :=
        Finset.sum_congr rfl (fun x _ => (hfib x).symm)
    _ = ((Finset.univ.filter P).biUnion
          (fun x => Finset.univ.filter (fun u : IsoVec E q => (⟦u⟧ : GQPt D) = x))).card := by
        rw [Finset.card_biUnion]
        intro a _ b _ hab
        exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hab (h1.symm.trans h2))
    _ = (Finset.univ.filter (fun u : IsoVec E q => P ⟦u⟧)).card := by
        congr 1; ext u; simp

/-! #### Explicit unitary automorphisms (`swap`, `shear`, `scaleE`) -/

private def swapVec (u : Vec E) : Vec E := ![u 1, u 0, u 2]

private lemma swapVec_invol (u : Vec E) : swapVec (swapVec u) = u := by
  ext i; fin_cases i <;> rfl

private lemma H_swapVec (u v : Vec E) : H q (swapVec u) (swapVec v) = H q u v := by
  simp only [H, swapVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private def shearVec (q : ℕ) (a b : E) (u : Vec E) : Vec E :=
  ![u 0, u 1 + a * u 0 - conj q b * u 2, u 2 + b * u 0]

private lemma H_shearVec (D : GQData E q) {a b : E} (hab : tr q a + b * conj q b = 0)
    (u v : Vec E) : H q (shearVec q a b u) (shearVec q a b v) = H q u v := by
  simp only [H, shearVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    conj_add D, conj_sub D, conj_mul, conj_conj D]
  have htr : a + conj q a + b * conj q b = 0 := hab
  linear_combination u 0 * conj q (v 0) * htr

private lemma shearVec_inv (D : GQData E q) {a b : E} (hab : tr q a + b * conj q b = 0)
    (u : Vec E) : shearVec q (conj q a) (-b) (shearVec q a b u) = u := by
  ext i
  fin_cases i
  · rfl
  · simp [shearVec, conj_neg D]
    have htr : a + conj q a + b * conj q b = 0 := hab
    linear_combination u 0 * htr
  · simp [shearVec]

private lemma shearVec_cond_inv (D : GQData E q) {a b : E} (hab : tr q a + b * conj q b = 0) :
    tr q (conj q a) + (-b) * conj q (-b) = 0 := by
  rw [tr_conj D, conj_neg D, neg_mul_neg]
  exact hab

private def mkIsoAut (D : GQData E q) (f g : Vec E → Vec E)
    (hfg : ∀ u, f (g u) = u) (hgf : ∀ u, g (f u) = u)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfsmul : ∀ (c : E) u, f (fun i => c * u i) = fun i => c * f u i)
    (hgsmul : ∀ (c : E) u, g (fun i => c * u i) = fun i => c * g u i)
    (hfQ : ∀ u, Q q u = 0 → Q q (f u) = 0) (hgQ : ∀ u, Q q u = 0 → Q q (g u) = 0)
    (hftr : ∀ u v, tr q (H q (f u) (f v)) = 0 ↔ tr q (H q u v) = 0) :
    gqGraph D ≃g gqGraph D := by
  let fIso : IsoVec E q → IsoVec E q := fun u =>
    ⟨f u.1, fun h => u.2.1 (by rw [← hgf u.1, h, hg0]), hfQ u.1 u.2.2⟩
  let gIso : IsoVec E q → IsoVec E q := fun u =>
    ⟨g u.1, fun h => u.2.1 (by rw [← hfg u.1, h, hf0]), hgQ u.1 u.2.2⟩
  let fQ : GQPt D → GQPt D := Quotient.lift (fun u => ⟦fIso u⟧) (by
    intro u v ⟨c, hc⟩
    exact Quotient.sound ⟨c, by change f v.1 = _; rw [hc, hfsmul]⟩)
  let gQ : GQPt D → GQPt D := Quotient.lift (fun u => ⟦gIso u⟧) (by
    intro u v ⟨c, hc⟩
    exact Quotient.sound ⟨c, by change g v.1 = _; rw [hc, hgsmul]⟩)
  have h1 : Function.LeftInverse gQ fQ := fun x => Quotient.inductionOn x (fun u => by
    change (⟦gIso (fIso u)⟧ : GQPt D) = ⟦u⟧
    congr 1; exact Subtype.ext (hgf u.1))
  have h2 : Function.RightInverse gQ fQ := fun x => Quotient.inductionOn x (fun u => by
    change (⟦fIso (gIso u)⟧ : GQPt D) = ⟦u⟧
    congr 1; exact Subtype.ext (hfg u.1))
  refine ⟨⟨fQ, gQ, h1, h2⟩, ?_⟩
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro u v
  change (fQ ⟦u⟧ ≠ fQ ⟦v⟧ ∧ tr q (H q (f u.1) (f v.1)) = 0) ↔
    ((⟦u⟧ : GQPt D) ≠ ⟦v⟧ ∧ tr q (H q u.1 v.1) = 0)
  rw [hftr, (show Function.Injective fQ from (Equiv.mk fQ gQ h1 h2).injective).ne_iff]

private def swapAut (D : GQData E q) : gqGraph D ≃g gqGraph D :=
  mkIsoAut D swapVec swapVec swapVec_invol swapVec_invol
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (fun c u => by ext i; fin_cases i <;> rfl)
    (fun c u => by ext i; fin_cases i <;> rfl)
    (fun u hu => by unfold Q; rw [H_swapVec]; exact hu)
    (fun u hu => by unfold Q; rw [H_swapVec]; exact hu)
    (fun u v => by rw [H_swapVec])

private def shearAut (D : GQData E q) (a b : E) (hab : tr q a + b * conj q b = 0) :
    gqGraph D ≃g gqGraph D :=
  mkIsoAut D (shearVec q a b) (shearVec q (conj q a) (-b))
    (fun u => by
      have h := shearVec_inv D (shearVec_cond_inv D hab) u
      simpa [conj_conj D, neg_neg] using h)
    (shearVec_inv D hab)
    (by ext i; fin_cases i <;> simp [shearVec])
    (by ext i; fin_cases i <;> simp [shearVec])
    (fun c u => by ext i; fin_cases i <;> simp [shearVec] <;> ring)
    (fun c u => by ext i; fin_cases i <;> simp [shearVec] <;> ring)
    (fun u hu => by unfold Q; rw [H_shearVec D hab]; exact hu)
    (fun u hu => by unfold Q; rw [H_shearVec D (shearVec_cond_inv D hab)]; exact hu)
    (fun u v => by rw [H_shearVec D hab])

private def scaleAut (D : GQData E q) (c : Eˣ) : gqGraph D ≃g gqGraph D :=
  mkIsoAut D (fun u i => (c : E) * u i) (fun u i => (c⁻¹ : E) * u i)
    (fun u => by ext i; simp)
    (fun u => by ext i; simp)
    (by ext i; simp)
    (by ext i; simp)
    (fun d u => by ext i; ring)
    (fun d u => by ext i; ring)
    (fun u hu => by rw [Q_smul, hu, mul_zero])
    (fun u hu => by rw [Q_smul, hu, mul_zero])
    (fun u v => by
      rw [H_smul_left, H_smul_right, ← mul_assoc]
      have hcc : (c : E) * conj q (c : E) ∈ KF D := by
        change conj q ((c : E) * conj q (c : E)) = _
        rw [conj_mul, conj_conj D, mul_comm]
      rw [tr_mul_KF D hcc]
      have hne : (c : E) * conj q (c : E) ≠ 0 := by
        apply mul_ne_zero c.ne_zero
        intro h0
        have := congrArg (conj (E := E) q) h0
        rw [conj_conj D, conj_zero D] at this
        exact c.ne_zero this
      simp [hne])

private def e₁Vec (D : GQData E q) : IsoVec E q :=
  ⟨![(0 : E), 1, 0], by
    refine ⟨fun h => one_ne_zero (α := E) (by simpa using congrFun h 1), ?_⟩
    simp [Q, H, conj_zero D]⟩

private lemma exists_aut_to_e1 (D : GQData E q) (x : GQPt D) :
    ∃ φ : gqGraph D ≃g gqGraph D, φ x = ⟦e₁Vec D⟧ := by
  refine Quotient.inductionOn x ?_
  intro u
  by_cases h0 : u.1 0 = 0
  · have h2 : u.1 2 = 0 := by
      have hQ := u.2.2
      simp only [Q, H, h0, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
      exact (mul_eq_zero.mp hQ).elim id (fun h => by
        have := congrArg (conj (E := E) q) h
        rwa [conj_conj D, conj_zero D] at this)
    have h1 : u.1 1 ≠ 0 := by
      intro h1; apply u.2.1; ext i; fin_cases i <;> assumption
    refine ⟨scaleAut D (Units.mk0 (u.1 1)⁻¹ (inv_ne_zero h1)), ?_⟩
    dsimp only [scaleAut, mkIsoAut, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    apply Quotient.sound
    refine ⟨1, ?_⟩
    ext i; fin_cases i <;> simp [e₁Vec, h0, h2, inv_mul_cancel₀ h1]
  · let a := u.1 1 * (u.1 0)⁻¹
    let b := u.1 2 * (u.1 0)⁻¹
    have hab : tr q a + b * conj q b = 0 := by
      have hQ := u.2.2
      simp only [Q, H] at hQ
      have hc0 : conj q (u.1 0) ≠ 0 := fun h => h0 (by
        have := congrArg (conj (E := E) q) h; rwa [conj_conj D, conj_zero D] at this)
      have htr : tr q a + b * conj q b =
          (u.1 0 * conj q (u.1 0))⁻¹ *
            (u.1 0 * conj q (u.1 1) + u.1 1 * conj q (u.1 0) + u.1 2 * conj q (u.1 2)) := by
        simp only [tr, a, b, conj_mul, conj_inv]
        field_simp [h0, hc0]
        ring
      rw [htr, hQ, mul_zero]
    let φ1 := shearAut D (conj q a) (-b) (shearVec_cond_inv D hab)
    let φ2 := swapAut D
    let φ3 := scaleAut D (Units.mk0 (u.1 0)⁻¹ (inv_ne_zero h0))
    refine ⟨(φ1.trans φ2).trans φ3, ?_⟩
    dsimp only [φ1, φ2, φ3, shearAut, swapAut, scaleAut, mkIsoAut, RelIso.trans_apply,
      RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    apply Quotient.sound
    refine ⟨1, ?_⟩
    have hstep1 : shearVec q (conj q a) (-b) u.1 = ![u.1 0, 0, 0] := by
      have hu : u.1 = shearVec q a b ![u.1 0, 0, 0] := by
        ext i; fin_cases i
        · rfl
        · simp [shearVec, a, mul_assoc, inv_mul_cancel₀ h0]
        · simp [shearVec, b, mul_assoc, inv_mul_cancel₀ h0]
      conv_lhs => rw [hu]
      rw [shearVec_inv D hab]
    ext i
    change (e₁Vec D).1 i =
      (1 : E) * (fun i => (u.1 0)⁻¹ * (swapVec (shearVec q (conj q a) (-b) u.1)) i) i
    rw [hstep1]
    fin_cases i <;> simp [e₁Vec, swapVec, inv_mul_cancel₀ h0]

/-! #### Cardinality of `IsoVec`, `GQPt`, and SRG parameters `k, λ, μ` -/

private lemma card_IsoVec (D : GQData E q) :
    Fintype.card (IsoVec E q) = (q ^ 3 + 1) * (q ^ 2 - 1) := by
  have hq2 : 2 ≤ q := D.hq2
  classical
  have hsplit : Fintype.card (IsoVec E q) =
      (Finset.univ.filter (fun u : IsoVec E q => u.1 0 = 0)).card +
      (Finset.univ.filter (fun u : IsoVec E q => u.1 0 ≠ 0)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    change Finset.univ.card = _
    congr 1; ext u; simp [em]
  have hzero : (Finset.univ.filter (fun u : IsoVec E q => u.1 0 = 0)).card = q ^ 2 - 1 := by
    have hcardE : Fintype.card Eˣ = q ^ 2 - 1 := by
      rw [Fintype.card_units, D.hcard]
    rw [← hcardE]
    refine Finset.card_bij (fun u hu => Units.mk0 (u.1 1) (by
      have h0 : u.1 0 = 0 := (Finset.mem_filter.mp hu).2
      have hQ := u.2.2
      simp only [Q, H, h0, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
      have h2 : u.1 2 = 0 := (mul_eq_zero.mp hQ).elim id (fun h => by
        have := congrArg (conj (E := E) q) h; rwa [conj_conj D, conj_zero D] at this)
      intro h1; apply u.2.1; ext i; fin_cases i <;> assumption)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ h
      have h01 : u₁.1 0 = 0 := (Finset.mem_filter.mp hu₁).2
      have h02 : u₂.1 0 = 0 := (Finset.mem_filter.mp hu₂).2
      have h1 : u₁.1 1 = u₂.1 1 := congrArg Units.val h
      have h21 : u₁.1 2 = 0 := by
        have hQ := u₁.2.2
        simp only [Q, H, h01, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
        exact (mul_eq_zero.mp hQ).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      have h22 : u₂.1 2 = 0 := by
        have hQ := u₂.2.2
        simp only [Q, H, h02, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
        exact (mul_eq_zero.mp hQ).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      apply Subtype.ext; ext i; fin_cases i
      · exact h01.trans h02.symm
      · exact h1
      · exact h21.trans h22.symm
    · intro c _
      refine ⟨⟨![0, (c : E), 0], ⟨fun h => c.ne_zero (by simpa using congrFun h 1),
        by simp [Q, H, conj_zero D]⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Units.ext rfl⟩
  have hnonzero :
      (Finset.univ.filter (fun u : IsoVec E q => u.1 0 ≠ 0)).card = (q ^ 2 - 1) * q ^ 3 := by
    let S := (Finset.univ : Finset (Eˣ × E)).sigma (fun p₀₂ =>
      Finset.univ.filter (fun u₁ : E =>
        tr q ((p₀₂.1 : E) * conj q u₁) = -(p₀₂.2 * conj q p₀₂.2)))
    have hScard : S.card = (q ^ 2 - 1) * q ^ 3 := by
      rw [Finset.card_sigma]
      have hfib : ∀ p₀₂ : Eˣ × E,
          (Finset.univ.filter (fun u₁ : E =>
            tr q ((p₀₂.1 : E) * conj q u₁) = -(p₀₂.2 * conj q p₀₂.2))).card = q := by
        intro ⟨u₀, u₂⟩
        apply card_tr_mul_conj_fiber D u₀.ne_zero
        refine (KF D).neg_mem ?_
        change conj q (u₂ * conj q u₂) = u₂ * conj q u₂
        rw [conj_mul, conj_conj D, mul_comm]
      rw [Finset.sum_congr rfl (fun p₀₂ _ => hfib p₀₂)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_units,
        D.hcard, smul_eq_mul]
      ring
    rw [← hScard]
    refine Finset.card_bij
      (fun u hu => ⟨(Units.mk0 (u.1 0) (Finset.mem_filter.mp hu).2, u.1 2), u.1 1⟩) ?_ ?_ ?_
    · intro u hu
      simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      have hQ := u.2.2
      simp only [Q, H] at hQ
      have htr : tr q (u.1 0 * conj q (u.1 1)) = u.1 0 * conj q (u.1 1) + u.1 1 * conj q (u.1 0) := by
        simp only [tr, conj_mul, conj_conj D]; ring
      simp only [Units.val_mk0]
      rw [htr]
      exact eq_neg_of_add_eq_zero_left hQ
    · intro u₁ _ u₂ _ h
      have h0 : u₁.1 0 = u₂.1 0 := by
        have := congrArg (fun z => (z.1.1 : E)) h; simpa using this
      have h2 : u₁.1 2 = u₂.1 2 := by
        have := congrArg (fun z => z.1.2) h; simpa using this
      have h1 : u₁.1 1 = u₂.1 1 := by
        have := congrArg Sigma.snd h; simpa using this
      apply Subtype.ext; ext i; fin_cases i <;> assumption
    · intro ⟨⟨u₀, u₂⟩, u₁⟩ hmem
      rw [Finset.mem_sigma, Finset.mem_filter] at hmem
      have hQ : Q q (![(u₀ : E), u₁, u₂]) = 0 := by
        simp only [Q, H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have htr : tr q ((u₀ : E) * conj q u₁) =
            (u₀ : E) * conj q u₁ + u₁ * conj q (u₀ : E) := by
          simp only [tr, conj_mul, conj_conj D]; ring
        have hEq := hmem.2.2
        rw [htr] at hEq
        linear_combination hEq
      refine ⟨⟨![(u₀ : E), u₁, u₂], ⟨fun h => u₀.ne_zero (by simpa using congrFun h 0), hQ⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀.ne_zero⟩,
        Sigma.ext (Prod.ext (Units.ext rfl) rfl) (heq_of_eq rfl)⟩
  rw [hsplit, hzero, hnonzero]
  ring

private lemma card_GQPt (D : GQData E q) :
    Fintype.card (GQPt D) = (q ^ 3 + 1) * (q + 1) := by
  classical
  have hq2 : 2 ≤ q := D.hq2
  have h := card_GQPt_filter_mul D (fun _ => True)
  simp only [Finset.filter_true, Finset.card_univ] at h
  rw [card_IsoVec D] at h
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  rw [hfac, ← mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

private lemma card_tr_zero_ne_zero (D : GQData E q) :
    (Finset.univ.filter (fun x : E => x ≠ 0 ∧ tr q x = 0)).card = q - 1 := by
  have h0 : (Finset.univ.filter (fun x : E => tr q x = 0)).card = q :=
    card_tr_fiber D 0 (KF D).zero_mem
  have hmem : (0 : E) ∈ Finset.univ.filter (fun x : E => tr q x = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, tr_zero D⟩
  have hEq : Finset.univ.filter (fun x : E => x ≠ 0 ∧ tr q x = 0) =
      (Finset.univ.filter (fun x : E => tr q x = 0)).erase 0 := by
    ext x; simp [and_comm]
  rw [hEq, Finset.card_erase_of_mem hmem, h0]

private lemma gq_deg_e1 (D : GQData E q) :
    (Finset.univ.filter (fun y : GQPt D => (gqGraph D).Adj ⟦e₁Vec D⟧ y)).card =
      q * (q ^ 2 + 1) := by
  classical
  have hq2 : 2 ≤ q := D.hq2
  have hmul := card_GQPt_filter_mul D (fun y => (gqGraph D).Adj ⟦e₁Vec D⟧ y)
  have hcond : ∀ u : IsoVec E q,
      (gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧ ↔
        (u.1 0 = 0 ∧ u.1 1 ∉ KF D) ∨ (u.1 0 ≠ 0 ∧ tr q (u.1 0) = 0) := by
    intro u
    have htrH : tr q (H q (e₁Vec D).1 u.1) = tr q (u.1 0) := by
      simp only [H, e₁Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, one_mul, zero_add, add_zero, tr_conj D]
    change ((⟦e₁Vec D⟧ : GQPt D) ≠ ⟦u⟧ ∧ tr q (H q (e₁Vec D).1 u.1) = 0) ↔ _
    rw [htrH]
    by_cases h0 : u.1 0 = 0
    · have h2 : u.1 2 = 0 := by
        have hQ := u.2.2
        simp only [Q, H, h0, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
        exact (mul_eq_zero.mp hQ).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      have h1 : u.1 1 ≠ 0 := by
        intro h1; apply u.2.1; ext i; fin_cases i <;> assumption
      simp only [h0, tr_zero D, and_true, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      constructor
      · intro hne hmem
        apply hne
        apply Quotient.sound
        refine ⟨Units.mk0 ⟨u.1 1, hmem⟩ (fun h => h1 (congrArg Subtype.val h)), ?_⟩
        ext i; fin_cases i <;> simp [e₁Vec, h0, h2]
      · intro hnot heq
        obtain ⟨c, hc⟩ := Quotient.exact heq
        have h1eq : u.1 1 = ((c : KF D) : E) := by
          simpa [e₁Vec] using congrFun hc 1
        exact hnot (h1eq ▸ (c : KF D).2)
    · simp only [h0, false_and, false_or, ne_eq, not_false_eq_true, true_and]
      have hne : (⟦e₁Vec D⟧ : GQPt D) ≠ ⟦u⟧ := by
        intro heq
        obtain ⟨c, hc⟩ := Quotient.exact heq
        exact h0 (by simpa [e₁Vec] using congrFun hc 0)
      simp [hne]
  have hA : (Finset.univ.filter (fun u : IsoVec E q => u.1 0 = 0 ∧ u.1 1 ∉ KF D)).card =
      q * (q - 1) := by
    have hcard : (Finset.univ.filter (fun x : E => x ∉ KF D)).card = q ^ 2 - q := by
      have h1 : (Finset.univ.filter (fun x : E => x ∈ KF D)).card = q := by
        trans Fintype.card (KF D)
        swap; · exact card_KF D
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro y _; exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
      have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun x : E => x ∈ KF D)
      rw [Finset.card_univ, D.hcard, h1] at h2
      omega
    have hqfac : q ^ 2 - q = q * (q - 1) := by
      zify [show 1 ≤ q by omega, show q ≤ q ^ 2 by nlinarith]; ring
    rw [← hqfac, ← hcard]
    refine Finset.card_bij (fun u _ => u.1 1) ?_ ?_ ?_
    · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
    · intro u₁ hu₁ u₂ hu₂ h
      have h01 := (Finset.mem_filter.mp hu₁).2.1
      have h02 := (Finset.mem_filter.mp hu₂).2.1
      have h21 : u₁.1 2 = 0 := by
        have hQ := u₁.2.2
        simp only [Q, H, h01, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
        exact (mul_eq_zero.mp hQ).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      have h22 : u₂.1 2 = 0 := by
        have hQ := u₂.2.2
        simp only [Q, H, h02, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
        exact (mul_eq_zero.mp hQ).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      apply Subtype.ext; ext i; fin_cases i
      · exact h01.trans h02.symm
      · exact h
      · exact h21.trans h22.symm
    · intro x hx
      have hxnot : x ∉ KF D := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := fun h => hxnot (h ▸ (KF D).zero_mem)
      exact ⟨⟨![0, x, 0], ⟨fun h => hx0 (by simpa using congrFun h 1), by simp [Q, H, conj_zero D]⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hxnot⟩, rfl⟩
  have hB : (Finset.univ.filter (fun u : IsoVec E q => u.1 0 ≠ 0 ∧ tr q (u.1 0) = 0)).card =
      (q - 1) * q ^ 3 := by
    let T0 := Finset.univ.filter (fun x : E => x ≠ 0 ∧ tr q x = 0)
    let S := (T0 ×ˢ (Finset.univ : Finset E)).sigma (fun p₀₂ =>
      Finset.univ.filter (fun u₁ : E =>
        tr q (p₀₂.1 * conj q u₁) = -(p₀₂.2 * conj q p₀₂.2)))
    have hScard : S.card = (q - 1) * q ^ 3 := by
      rw [Finset.card_sigma]
      have hfib : ∀ p₀₂ ∈ T0 ×ˢ (Finset.univ : Finset E),
          (Finset.univ.filter (fun u₁ : E =>
            tr q (p₀₂.1 * conj q u₁) = -(p₀₂.2 * conj q p₀₂.2))).card = q := by
        intro ⟨u₀, u₂⟩ hmem
        have hu₀ : u₀ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2.1
        apply card_tr_mul_conj_fiber D hu₀
        refine (KF D).neg_mem ?_
        change conj q (u₂ * conj q u₂) = u₂ * conj q u₂
        rw [conj_mul, conj_conj D, mul_comm]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product,
        card_tr_zero_ne_zero D, Finset.card_univ, D.hcard, smul_eq_mul]
      ring
    rw [← hScard]
    refine Finset.card_bij (fun u _ => ⟨(u.1 0, u.1 2), u.1 1⟩) ?_ ?_ ?_
    · intro u hu
      have ⟨h0, htr0⟩ := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨⟨Finset.mem_univ _, h0, htr0⟩, Finset.mem_univ _⟩, Finset.mem_univ _, ?_⟩
      have hQ := u.2.2
      simp only [Q, H] at hQ
      have htr : tr q (u.1 0 * conj q (u.1 1)) = u.1 0 * conj q (u.1 1) + u.1 1 * conj q (u.1 0) := by
        simp only [tr, conj_mul, conj_conj D]; ring
      simp only [Units.val_mk0]
      rw [htr]
      exact eq_neg_of_add_eq_zero_left hQ
    · intro u₁ _ u₂ _ h
      have h0 : u₁.1 0 = u₂.1 0 := congrArg (fun z => z.1.1) h
      have h2 : u₁.1 2 = u₂.1 2 := congrArg (fun z => z.1.2) h
      have h1 : u₁.1 1 = u₂.1 1 := congrArg Sigma.snd h
      apply Subtype.ext; ext i; fin_cases i <;> assumption
    · intro ⟨⟨u₀, u₂⟩, u₁⟩ hmem
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hmem
      have hQ : Q q (![u₀, u₁, u₂]) = 0 := by
        simp only [Q, H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have htr : tr q (u₀ * conj q u₁) = u₀ * conj q u₁ + u₁ * conj q u₀ := by
          simp only [tr, conj_mul, conj_conj D]; ring
        have hEq := hmem.2.2
        rw [htr] at hEq
        linear_combination hEq
      refine ⟨⟨![u₀, u₁, u₂], ⟨fun h => hmem.1.1.2.1 (by simpa using congrFun h 0), hQ⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1.1.2.1, hmem.1.1.2.2⟩, rfl⟩
  have htot : (Finset.univ.filter (fun u : IsoVec E q => (gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧)).card =
      q * (q ^ 2 + 1) * (q - 1) := by
    have heq : Finset.univ.filter (fun u : IsoVec E q => (gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧) =
        Finset.univ.filter (fun u : IsoVec E q => u.1 0 = 0 ∧ u.1 1 ∉ KF D) ∪
        Finset.univ.filter (fun u : IsoVec E q => u.1 0 ≠ 0 ∧ tr q (u.1 0) = 0) := by
      ext u; simp [hcond]
    rw [heq, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.1 h1.1)), hA, hB]
    ring
  rw [htot] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

private lemma gq_deg (D : GQData E q) (x : GQPt D) :
    (Finset.univ.filter (fun y : GQPt D => (gqGraph D).Adj x y)).card =
      q * (q ^ 2 + 1) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_aut_to_e1 D x
  rw [← gq_deg_e1 D]
  refine Finset.card_bij (fun y _ => φ y) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, by rw [← hφ]; exact φ.map_rel_iff.mpr hy.2⟩
  · intro _ _ _ _ h; exact φ.injective h
  · intro z hz
    rw [Finset.mem_filter] at hz
    refine ⟨φ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply z⟩
    rw [← φ.map_rel_iff, hφ, φ.apply_symm_apply]
    exact hz.2

private lemma gq_common_e1_sameLine (D : GQData E q) {β : E} (hβ : β ∉ KF D) :
    let v : IsoVec E q := ⟨![0, β, 0],
      ⟨fun h => hβ ((by simpa using congrFun h 1 : β = 0) ▸ (KF D).zero_mem),
       by simp [Q, H, conj_zero D]⟩⟩
    (Finset.univ.filter (fun w : GQPt D =>
      (gqGraph D).Adj ⟦e₁Vec D⟧ w ∧ (gqGraph D).Adj ⟦v⟧ w)).card = q - 1 := by
  classical
  intro v
  have hq2 : 2 ≤ q := D.hq2
  have hmul := card_GQPt_filter_mul D
    (fun w => (gqGraph D).Adj ⟦e₁Vec D⟧ w ∧ (gqGraph D).Adj ⟦v⟧ w)
  have hβ0 : β ≠ 0 := fun h => hβ (h ▸ (KF D).zero_mem)
  have hcond : ∀ u : IsoVec E q,
      ((gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧ ∧ (gqGraph D).Adj ⟦v⟧ ⟦u⟧) ↔
        u.1 0 = 0 ∧ u.1 1 ∉ KF D ∧ (∀ c : KF D, u.1 1 ≠ (c : E) * β) := by
    intro u
    have htr1 : tr q (H q (e₁Vec D).1 u.1) = tr q (u.1 0) := by
      simp only [H, e₁Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, one_mul, zero_add, add_zero, tr_conj D]
    have htr2 : tr q (H q v.1 u.1) = tr q (β * conj q (u.1 0)) := by
      simp only [H, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, zero_add, add_zero]
    constructor
    · intro ⟨h1, h2⟩
      have ht1 : tr q (1 * conj q (u.1 0)) = 0 := by
        rw [one_mul, tr_conj D, ← htr1]; exact h1.2
      have ht2 : tr q (β * conj q (u.1 0)) = 0 := by
        rw [← htr2]; exact h2.2
      have h0 : u.1 0 = 0 := by
        have huniq := card_tr_pair_eq D (u := (1 : E)) (v := β) one_ne_zero
          (fun c h => hβ (by rw [h, mul_one]; exact c.2)) 0 0 (KF D).zero_mem (KF D).zero_mem
        have hmem1 : u.1 0 ∈ Finset.univ.filter
            (fun x : E => tr q (1 * conj q x) = 0 ∧ tr q (β * conj q x) = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1, ht2⟩
        have hmem0 : (0 : E) ∈ Finset.univ.filter
            (fun x : E => tr q (1 * conj q x) = 0 ∧ tr q (β * conj q x) = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [conj_zero D, tr_zero D],
            by simp [conj_zero D, tr_zero D]⟩
        exact Finset.card_le_one.mp (le_of_eq huniq) _ hmem1 _ hmem0
      have h2z : u.1 2 = 0 := by
        have hQ := u.2.2
        simp only [Q, H, h0, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
        exact (mul_eq_zero.mp hQ).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      have h1nz : u.1 1 ≠ 0 := by
        intro h1z; apply u.2.1; ext i; fin_cases i <;> assumption
      refine ⟨h0, ?_, ?_⟩
      · intro hmem
        apply h1.1
        apply Quotient.sound
        refine ⟨Units.mk0 ⟨u.1 1, hmem⟩ (fun h => h1nz (congrArg Subtype.val h)), ?_⟩
        ext i; fin_cases i <;> simp [e₁Vec, h0, h2z]
      · intro c hc
        have hc0 : (c : E) ≠ 0 := fun h => h1nz (by rw [hc, h, zero_mul])
        apply h2.1
        apply Quotient.sound
        refine ⟨Units.mk0 c (fun h => hc0 (congrArg Subtype.val h)), ?_⟩
        ext i; fin_cases i <;> simp [v, h0, h2z, hc]
    · intro ⟨h0, hnotK, hnotB⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro heq
        obtain ⟨c, hc⟩ := Quotient.exact heq
        have h1eq : u.1 1 = ((c : KF D) : E) := by simpa [e₁Vec] using congrFun hc 1
        exact hnotK (h1eq ▸ (c : KF D).2)
      · change tr q (H q (e₁Vec D).1 u.1) = 0; rw [htr1, h0, tr_zero D]
      · intro heq
        obtain ⟨c, hc⟩ := Quotient.exact heq
        have h1eq : u.1 1 = ((c : KF D) : E) * β := by simpa [v] using congrFun hc 1
        exact hnotB c.val h1eq
      · change tr q (H q v.1 u.1) = 0; rw [htr2, h0, conj_zero D, mul_zero, tr_zero D]
  have hcount : (Finset.univ.filter (fun x : E =>
      x ∉ KF D ∧ ∀ c : KF D, x ≠ (c : E) * β)).card = (q - 1) * (q - 1) := by
    let S1 : Finset E := Finset.univ.image (Subtype.val : KF D → E)
    let S2 : Finset E := Finset.univ.image (fun c : KF D => (c : E) * β)
    have hS1 : S1.card = q := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_KF D]
    have hS2 : S2.card = q := by
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (mul_right_cancel₀ hβ0 h)),
        Finset.card_univ, card_KF D]
    have hinter : S1 ∩ S2 = {0} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, S1, S2]
      constructor
      · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
        by_contra hne
        have hb0 : (b : E) ≠ 0 := fun h => hne (by rw [← hb, h, zero_mul])
        have hβmem : β ∈ KF D := by
          have : β = (b : E)⁻¹ * (a : E) := by
            rw [← hb, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
          rw [this]
          exact (KF D).mul_mem ((KF D).inv_mem b.2) a.2
        exact hβ hβmem
      · rintro rfl
        exact ⟨⟨0, rfl⟩, ⟨0, zero_mul β⟩⟩
    have hunion : (S1 ∪ S2).card = 2 * q - 1 := by
      have h := Finset.card_union_add_card_inter S1 S2
      rw [hS1, hS2, hinter, Finset.card_singleton] at h
      omega
    have hfilt : Finset.univ.filter (fun x : E =>
        x ∉ KF D ∧ ∀ c : KF D, x ≠ (c : E) * β) = Finset.univ \ (S1 ∪ S2) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_union, Finset.mem_image, S1, S2]
      constructor
      · rintro ⟨h1, h2⟩ (⟨c, rfl⟩ | ⟨c, rfl⟩)
        · exact h1 c.2
        · exact h2 c rfl
      · intro h
        refine ⟨fun hx => h (Or.inl ⟨⟨x, hx⟩, rfl⟩), fun c hc => h (Or.inr ⟨c, hc.symm⟩)⟩
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, D.hcard, hunion]
    have h2q : 2 * q - 1 ≤ q ^ 2 := by
      have hsq : 2 * q ≤ q ^ 2 := by nlinarith
      omega
    zify [show 1 ≤ q by omega, show 1 ≤ 2 * q by omega, h2q]
    ring
  have hIso : (Finset.univ.filter (fun u : IsoVec E q =>
      (gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧ ∧ (gqGraph D).Adj ⟦v⟧ ⟦u⟧)).card = (q - 1) * (q - 1) := by
    rw [← hcount]
    refine Finset.card_bij (fun u _ => u.1 1) ?_ ?_ ?_
    · intro u hu
      have h := (hcond u).mp (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2⟩
    · intro u₁ hu₁ u₂ hu₂ h
      have h01 := ((hcond u₁).mp (Finset.mem_filter.mp hu₁).2).1
      have h02 := ((hcond u₂).mp (Finset.mem_filter.mp hu₂).2).1
      have h21 : u₁.1 2 = 0 := by
        have hQ := u₁.2.2
        simp only [Q, H, h01, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
        exact (mul_eq_zero.mp hQ).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      have h22 : u₂.1 2 = 0 := by
        have hQ := u₂.2.2
        simp only [Q, H, h02, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
        exact (mul_eq_zero.mp hQ).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      apply Subtype.ext; ext i; fin_cases i
      · exact h01.trans h02.symm
      · exact h
      · exact h21.trans h22.symm
    · intro x hx
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := fun h => h1 (h ▸ (KF D).zero_mem)
      let u : IsoVec E q := ⟨![0, x, 0], ⟨fun h => hx0 (by simpa using congrFun h 1),
        by simp [Q, H, conj_zero D]⟩⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond u).mpr ⟨rfl, h1, h2⟩⟩, rfl⟩
  rw [hIso] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

private lemma gq_common_e1_alpha (D : GQData E q) {α : E} (hα0 : α ≠ 0) (hαtr : tr q α = 0) :
    let v : IsoVec E q := ⟨![α, 0, 0],
      ⟨fun h => hα0 (by simpa using congrFun h 0), by simp [Q, H, conj_zero D]⟩⟩
    (Finset.univ.filter (fun w : GQPt D =>
      (gqGraph D).Adj ⟦e₁Vec D⟧ w ∧ (gqGraph D).Adj ⟦v⟧ w)).card = q - 1 := by
  classical
  intro v
  have hq2 : 2 ≤ q := D.hq2
  have hmul := card_GQPt_filter_mul D
    (fun w => (gqGraph D).Adj ⟦e₁Vec D⟧ w ∧ (gqGraph D).Adj ⟦v⟧ w)
  have hαc : conj q α = -α := eq_neg_of_add_eq_zero_right hαtr
  have hcond : ∀ u : IsoVec E q,
      ((gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧ ∧ (gqGraph D).Adj ⟦v⟧ ⟦u⟧) ↔
        (u.1 0 ≠ 0 ∧ tr q (u.1 0) = 0) ∧ (u.1 1 ≠ 0 ∧ u.1 1 ∈ KF D) ∧ u.1 2 = 0 := by
    intro u
    have htr1 : tr q (H q (e₁Vec D).1 u.1) = tr q (u.1 0) := by
      simp only [H, e₁Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, one_mul, zero_add, add_zero, tr_conj D]
    have htr2 : tr q (H q v.1 u.1) = α * (conj q (u.1 1) - u.1 1) := by
      simp only [H, v, tr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, conj_zero D, mul_zero, add_zero, conj_mul, conj_conj D, hαc]
      ring
    constructor
    · intro ⟨h1, h2⟩
      have h0tr : tr q (u.1 0) = 0 := by rw [← htr1]; exact h1.2
      have h1K : u.1 1 ∈ KF D := by
        have h : α * (conj q (u.1 1) - u.1 1) = 0 := by rw [← htr2]; exact h2.2
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hα0)
      have h2z : u.1 2 = 0 := by
        have hQ := u.2.2
        simp only [Q, H] at hQ
        have h1c : conj q (u.1 1) = u.1 1 := h1K
        have h0c : conj q (u.1 0) = -u.1 0 := eq_neg_of_add_eq_zero_right h0tr
        rw [h1c, h0c] at hQ
        have h22 : u.1 2 * conj q (u.1 2) = 0 := by linear_combination hQ
        exact (mul_eq_zero.mp h22).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      have h0nz : u.1 0 ≠ 0 := by
        intro h0z
        have h1nz : u.1 1 ≠ 0 := by
          intro h1z; apply u.2.1; ext i; fin_cases i <;> assumption
        apply h1.1
        apply Quotient.sound
        refine ⟨Units.mk0 ⟨u.1 1, h1K⟩ (fun h => h1nz (congrArg Subtype.val h)), ?_⟩
        ext i; fin_cases i <;> simp [e₁Vec, h0z, h2z]
      have h1nz : u.1 1 ≠ 0 := by
        intro h1z
        have hcK : u.1 0 * α⁻¹ ∈ KF D := by
          change conj q (u.1 0 * α⁻¹) = u.1 0 * α⁻¹
          rw [conj_mul, conj_inv, eq_neg_of_add_eq_zero_right h0tr, hαc, inv_neg, neg_mul_neg]
        apply h2.1
        apply Quotient.sound
        refine ⟨Units.mk0 ⟨u.1 0 * α⁻¹, hcK⟩
          (fun h => h0nz (by
            have := congrArg Subtype.val h
            exact (mul_eq_zero.mp this).resolve_right (inv_ne_zero hα0))), ?_⟩
        ext i; fin_cases i <;> simp [v, h1z, h2z, mul_assoc, inv_mul_cancel₀ hα0]
      exact ⟨⟨h0nz, h0tr⟩, ⟨h1nz, h1K⟩, h2z⟩
    · intro ⟨⟨h0nz, h0tr⟩, ⟨h1nz, h1K⟩, _⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro heq
        obtain ⟨c, hc⟩ := Quotient.exact heq
        exact h0nz (by simpa [e₁Vec] using congrFun hc 0)
      · change tr q (H q (e₁Vec D).1 u.1) = 0; rw [htr1, h0tr]
      · intro heq
        obtain ⟨c, hc⟩ := Quotient.exact heq
        exact h1nz (by simpa [v] using congrFun hc 1)
      · change tr q (H q v.1 u.1) = 0
        rw [htr2, show conj q (u.1 1) = u.1 1 from h1K, sub_self, mul_zero]
  have hIso : (Finset.univ.filter (fun u : IsoVec E q =>
      (gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧ ∧ (gqGraph D).Adj ⟦v⟧ ⟦u⟧)).card = (q - 1) * (q - 1) := by
    let S := (Finset.univ.filter (fun x : E => x ≠ 0 ∧ tr q x = 0)) ×ˢ
      (Finset.univ : Finset (KF D)ˣ)
    have hScard : S.card = (q - 1) * (q - 1) := by
      rw [Finset.card_product, card_tr_zero_ne_zero D, Finset.card_univ, Fintype.card_units, card_KF D]
    rw [← hScard]
    refine Finset.card_bij (fun u hu =>
      (u.1 0, Units.mk0 ⟨u.1 1, ((hcond u).mp (Finset.mem_filter.mp hu).2).2.1.2⟩
        (fun h => ((hcond u).mp (Finset.mem_filter.mp hu).2).2.1.1 (congrArg Subtype.val h)))) ?_ ?_ ?_
    · intro u hu
      have h := (hcond u).mp (Finset.mem_filter.mp hu).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, Finset.mem_univ _⟩
    · intro u₁ hu₁ u₂ hu₂ h
      have h0 : u₁.1 0 = u₂.1 0 := congrArg Prod.fst h
      have h1 : u₁.1 1 = u₂.1 1 :=
        congrArg (fun z : E × (KF D)ˣ => ((z.2 : KF D) : E)) h
      have h21 := ((hcond u₁).mp (Finset.mem_filter.mp hu₁).2).2.2
      have h22 := ((hcond u₂).mp (Finset.mem_filter.mp hu₂).2).2.2
      apply Subtype.ext; ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h21.trans h22.symm
    · intro ⟨x, c⟩ hmem
      have ⟨hx0, hxtr⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      have hxc : conj q x = -x := eq_neg_of_add_eq_zero_right hxtr
      have hQ : Q q (![x, ((c : KF D) : E), 0]) = 0 := by
        simp only [Q, H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          conj_zero D, mul_zero, add_zero, hxc,
          show conj q ((c : KF D) : E) = _ from (c : KF D).2]
        ring
      let u : IsoVec E q := ⟨![x, ((c : KF D) : E), 0],
        ⟨fun h => hx0 (by simpa using congrFun h 0), hQ⟩⟩
      have hc0 : ((c : KF D) : E) ≠ 0 := fun h => c.ne_zero (Subtype.ext h)
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hcond u).mpr ⟨⟨hx0, hxtr⟩, ⟨hc0, (c : KF D).2⟩, rfl⟩⟩, ?_⟩
      exact Prod.ext rfl (Units.ext (Subtype.ext rfl))
  rw [hIso] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

private lemma gq_common_e1_nonadj (D : GQData E q) {v₀ : E} (hv₀tr : tr q v₀ ≠ 0) :
    let v : IsoVec E q := ⟨![v₀, 0, 0],
      ⟨fun h => hv₀tr ((by simpa using congrFun h 0 : v₀ = 0) ▸ tr_zero D),
       by simp [Q, H, conj_zero D]⟩⟩
    (Finset.univ.filter (fun w : GQPt D =>
      (gqGraph D).Adj ⟦e₁Vec D⟧ w ∧ (gqGraph D).Adj ⟦v⟧ w)).card = q ^ 2 + 1 := by
  classical
  intro v
  have hq2 : 2 ≤ q := D.hq2
  have hv₀0 : v₀ ≠ 0 := fun h => hv₀tr (h ▸ tr_zero D)
  have hmul := card_GQPt_filter_mul D
    (fun w => (gqGraph D).Adj ⟦e₁Vec D⟧ w ∧ (gqGraph D).Adj ⟦v⟧ w)
  have hcond : ∀ u : IsoVec E q,
      ((gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧ ∧ (gqGraph D).Adj ⟦v⟧ ⟦u⟧) ↔
        tr q (u.1 0) = 0 ∧ tr q (v₀ * conj q (u.1 1)) = 0 := by
    intro u
    have htr1 : tr q (H q (e₁Vec D).1 u.1) = tr q (u.1 0) := by
      simp only [H, e₁Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, one_mul, zero_add, add_zero, tr_conj D]
    have htr2 : tr q (H q v.1 u.1) = tr q (v₀ * conj q (u.1 1)) := by
      simp only [H, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, conj_zero D, mul_zero, add_zero]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨by rw [← htr1]; exact h1.2, by rw [← htr2]; exact h2.2⟩
    · intro ⟨h1, h2⟩
      refine ⟨⟨?_, by change tr q (H q (e₁Vec D).1 u.1) = 0; rw [htr1, h1]⟩,
              ⟨?_, by change tr q (H q v.1 u.1) = 0; rw [htr2, h2]⟩⟩
      · intro heq
        obtain ⟨c, hc⟩ := Quotient.exact heq
        have h1eq : u.1 1 = ((c : KF D) : E) := by simpa [e₁Vec] using congrFun hc 1
        rw [h1eq, show conj q ((c : KF D) : E) = ((c : KF D) : E) from (c : KF D).2,
          mul_comm, tr_mul_KF D (c : KF D).2] at h2
        have hc0 : ((c : KF D) : E) ≠ 0 := fun h => c.ne_zero (Subtype.ext h)
        exact hv₀tr ((mul_eq_zero.mp h2).resolve_left hc0)
      · intro heq
        obtain ⟨c, hc⟩ := Quotient.exact heq
        have h0eq : u.1 0 = ((c : KF D) : E) * v₀ := by simpa [v] using congrFun hc 0
        rw [h0eq, tr_mul_KF D (c : KF D).2] at h1
        have hc0 : ((c : KF D) : E) ≠ 0 := fun h => c.ne_zero (Subtype.ext h)
        exact hv₀tr ((mul_eq_zero.mp h1).resolve_left hc0)
  have hsplit : (Finset.univ.filter (fun u : IsoVec E q =>
      tr q (u.1 0) = 0 ∧ tr q (v₀ * conj q (u.1 1)) = 0)).card =
      (Finset.univ.filter (fun u : IsoVec E q => u.1 0 = 0 ∧ tr q (v₀ * conj q (u.1 1)) = 0)).card +
      (Finset.univ.filter (fun u : IsoVec E q =>
        (u.1 0 ≠ 0 ∧ tr q (u.1 0) = 0) ∧ tr q (v₀ * conj q (u.1 1)) = 0)).card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.1.1 h1.1))]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases h0 : u.1 0 = 0
    · simp [h0, tr_zero D]
    · simp [h0]
  have hA : (Finset.univ.filter (fun u : IsoVec E q =>
      u.1 0 = 0 ∧ tr q (v₀ * conj q (u.1 1)) = 0)).card = q - 1 := by
    have h0card := card_tr_mul_conj_fiber D hv₀0 0 (KF D).zero_mem
    have hmem0 : (0 : E) ∈ Finset.univ.filter (fun x : E => tr q (v₀ * conj q x) = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [conj_zero D, mul_zero, tr_zero D]⟩
    have hcardnz : (Finset.univ.filter (fun x : E => x ≠ 0 ∧ tr q (v₀ * conj q x) = 0)).card =
        q - 1 := by
      have : Finset.univ.filter (fun x : E => x ≠ 0 ∧ tr q (v₀ * conj q x) = 0) =
          (Finset.univ.filter (fun x : E => tr q (v₀ * conj q x) = 0)).erase 0 := by
        ext x; simp [and_comm]
      rw [this, Finset.card_erase_of_mem hmem0, h0card]
    rw [← hcardnz]
    refine Finset.card_bij (fun u _ => u.1 1) ?_ ?_ ?_
    · intro u hu
      have ⟨h0, htr2⟩ := (Finset.mem_filter.mp hu).2
      have h2z : u.1 2 = 0 := by
        have hQ := u.2.2
        simp only [Q, H, h0, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
        exact (mul_eq_zero.mp hQ).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      have h1nz : u.1 1 ≠ 0 := by
        intro h1z; apply u.2.1; ext i; fin_cases i <;> assumption
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1nz, htr2⟩
    · intro u₁ hu₁ u₂ hu₂ h
      have h01 := (Finset.mem_filter.mp hu₁).2.1
      have h02 := (Finset.mem_filter.mp hu₂).2.1
      have h21 : u₁.1 2 = 0 := by
        have hQ := u₁.2.2
        simp only [Q, H, h01, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
        exact (mul_eq_zero.mp hQ).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      have h22 : u₂.1 2 = 0 := by
        have hQ := u₂.2.2
        simp only [Q, H, h02, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
        exact (mul_eq_zero.mp hQ).elim id (fun hc => by
          have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
      apply Subtype.ext; ext i; fin_cases i
      · exact h01.trans h02.symm
      · exact h
      · exact h21.trans h22.symm
    · intro x hx
      have ⟨hx0, hxtr⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨⟨![0, x, 0], ⟨fun h => hx0 (by simpa using congrFun h 1), by simp [Q, H, conj_zero D]⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hxtr⟩, rfl⟩
  have hB : (Finset.univ.filter (fun u : IsoVec E q =>
      (u.1 0 ≠ 0 ∧ tr q (u.1 0) = 0) ∧ tr q (v₀ * conj q (u.1 1)) = 0)).card = (q - 1) * q ^ 2 := by
    let T0 := Finset.univ.filter (fun x : E => x ≠ 0 ∧ tr q x = 0)
    let S := (T0 ×ˢ (Finset.univ : Finset E)).sigma (fun p₀₂ =>
      Finset.univ.filter (fun u₁ : E =>
        tr q (p₀₂.1 * conj q u₁) = -(p₀₂.2 * conj q p₀₂.2) ∧ tr q (v₀ * conj q u₁) = 0))
    have hScard : S.card = (q - 1) * q ^ 2 := by
      rw [Finset.card_sigma]
      have hfib : ∀ p₀₂ ∈ T0 ×ˢ (Finset.univ : Finset E),
          (Finset.univ.filter (fun u₁ : E =>
            tr q (p₀₂.1 * conj q u₁) = -(p₀₂.2 * conj q p₀₂.2) ∧ tr q (v₀ * conj q u₁) = 0)).card = 1 := by
        intro ⟨u₀, u₂⟩ hmem
        have ⟨hu₀, hu₀tr⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
        have hli : ∀ c : KF D, v₀ ≠ (c : E) * u₀ := by
          intro c hc
          apply hv₀tr
          rw [hc, tr_mul_KF D c.2, hu₀tr, mul_zero]
        apply card_tr_pair_eq D hu₀ hli _ _ ?_ (KF D).zero_mem
        refine (KF D).neg_mem ?_
        change conj q (u₂ * conj q u₂) = u₂ * conj q u₂
        rw [conj_mul, conj_conj D, mul_comm]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product,
        card_tr_zero_ne_zero D, Finset.card_univ, D.hcard, smul_eq_mul, mul_one]
    rw [← hScard]
    refine Finset.card_bij (fun u _ => ⟨(u.1 0, u.1 2), u.1 1⟩) ?_ ?_ ?_
    · intro u hu
      have ⟨⟨h0, htr0⟩, htr2⟩ := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨⟨Finset.mem_univ _, h0, htr0⟩, Finset.mem_univ _⟩, Finset.mem_univ _, ?_, htr2⟩
      have hQ := u.2.2
      simp only [Q, H] at hQ
      have htr : tr q (u.1 0 * conj q (u.1 1)) = u.1 0 * conj q (u.1 1) + u.1 1 * conj q (u.1 0) := by
        simp only [tr, conj_mul, conj_conj D]; ring
      simp only [Units.val_mk0]
      rw [htr]
      exact eq_neg_of_add_eq_zero_left hQ
    · intro u₁ _ u₂ _ h
      have h0 : u₁.1 0 = u₂.1 0 := congrArg (fun z => z.1.1) h
      have h2 : u₁.1 2 = u₂.1 2 := congrArg (fun z => z.1.2) h
      have h1 : u₁.1 1 = u₂.1 1 := congrArg Sigma.snd h
      apply Subtype.ext; ext i; fin_cases i <;> assumption
    · intro ⟨⟨u₀, u₂⟩, u₁⟩ hmem
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hmem
      have hQ : Q q (![u₀, u₁, u₂]) = 0 := by
        simp only [Q, H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have htr : tr q (u₀ * conj q u₁) = u₀ * conj q u₁ + u₁ * conj q u₀ := by
          simp only [tr, conj_mul, conj_conj D]; ring
        have hEq := hmem.2.2.1
        rw [htr] at hEq
        linear_combination hEq
      exact ⟨⟨![u₀, u₁, u₂], ⟨fun h => hmem.1.1.2.1 (by simpa using congrFun h 0), hQ⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1.1.2, hmem.2.2.2⟩, rfl⟩
  have heq : (Finset.univ.filter (fun u : IsoVec E q =>
      (gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧ ∧ (gqGraph D).Adj ⟦v⟧ ⟦u⟧)).card =
      (q ^ 2 + 1) * (q - 1) := by
    have : Finset.univ.filter (fun u : IsoVec E q =>
        (gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧ ∧ (gqGraph D).Adj ⟦v⟧ ⟦u⟧) =
        Finset.univ.filter (fun u : IsoVec E q => tr q (u.1 0) = 0 ∧ tr q (v₀ * conj q (u.1 1)) = 0) := by
      ext u; simp [hcond]
    rw [this, hsplit, hA, hB]
    ring
  rw [heq] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

private lemma gq_common_e1 (D : GQData E q) (y : GQPt D) (hne : (⟦e₁Vec D⟧ : GQPt D) ≠ y) :
    (Finset.univ.filter (fun w : GQPt D =>
      (gqGraph D).Adj ⟦e₁Vec D⟧ w ∧ (gqGraph D).Adj y w)).card =
      if (gqGraph D).Adj ⟦e₁Vec D⟧ y then q - 1 else q ^ 2 + 1 := by
  classical
  refine Quotient.inductionOn y (fun u hne => ?_) hne
  by_cases h0 : u.1 0 = 0
  · have h2 : u.1 2 = 0 := by
      have hQ := u.2.2
      simp only [Q, H, h0, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
      exact (mul_eq_zero.mp hQ).elim id (fun hc => by
        have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
    have h1 : u.1 1 ≠ 0 := by
      intro h1; apply u.2.1; ext i; fin_cases i <;> assumption
    have hβ : u.1 1 ∉ KF D := by
      intro hmem; apply hne; apply Quotient.sound
      refine ⟨Units.mk0 ⟨u.1 1, hmem⟩ (fun h => h1 (congrArg Subtype.val h)), ?_⟩
      ext i; fin_cases i <;> simp [e₁Vec, h0, h2]
    have hadj : (gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧ := by
      refine ⟨hne, ?_⟩
      change tr q (H q (e₁Vec D).1 u.1) = 0
      simp [H, e₁Vec, h0, conj_zero D, tr_zero D]
    rw [if_pos hadj]
    have hueq : u = ⟨![0, u.1 1, 0],
        ⟨fun h => h1 (by simpa using congrFun h 1),
         by simp [Q, H, conj_zero D]⟩⟩ := by
      apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h2]
    rw [hueq]
    exact gq_common_e1_sameLine D hβ
  · let a := u.1 1 * (u.1 0)⁻¹
    let b := u.1 2 * (u.1 0)⁻¹
    have hab : tr q a + b * conj q b = 0 := by
      have hQ := u.2.2
      simp only [Q, H] at hQ
      have hc0 : conj q (u.1 0) ≠ 0 := fun h => h0 (by
        have := congrArg (conj (E := E) q) h; rwa [conj_conj D, conj_zero D] at this)
      have htr : tr q a + b * conj q b =
          (u.1 0 * conj q (u.1 0))⁻¹ *
            (u.1 0 * conj q (u.1 1) + u.1 1 * conj q (u.1 0) + u.1 2 * conj q (u.1 2)) := by
        simp only [tr, a, b, conj_mul, conj_inv]
        field_simp [h0, hc0]
        ring
      rw [htr, hQ, mul_zero]
    let φ := shearAut D (conj q a) (-b) (shearVec_cond_inv D hab)
    have hφe1 : φ ⟦e₁Vec D⟧ = ⟦e₁Vec D⟧ := by
      dsimp only [φ, shearAut, mkIsoAut, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      apply Quotient.sound; refine ⟨1, ?_⟩
      ext i; fin_cases i <;> simp [e₁Vec, shearVec]
    let v : IsoVec E q := ⟨![u.1 0, 0, 0],
      ⟨fun h => h0 (by simpa using congrFun h 0), by simp [Q, H, conj_zero D]⟩⟩
    have hφu : φ ⟦u⟧ = ⟦v⟧ := by
      dsimp only [φ, shearAut, mkIsoAut, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      apply Quotient.sound; refine ⟨1, ?_⟩
      have hu : u.1 = shearVec q a b v.1 := by
        ext i; fin_cases i
        · rfl
        · simp [shearVec, v, a, mul_assoc, inv_mul_cancel₀ h0]
        · simp [shearVec, v, b, mul_assoc, inv_mul_cancel₀ h0]
      change v.1 = fun i => (1 : E) * (shearVec q (conj q a) (-b) u.1) i
      have hstep : shearVec q (conj q a) (-b) u.1 = v.1 := by
        conv_lhs => rw [hu]
        exact shearVec_inv D hab v.1
      rw [hstep]
      ext i; simp
    have hbij : (Finset.univ.filter (fun w : GQPt D =>
        (gqGraph D).Adj ⟦e₁Vec D⟧ w ∧ (gqGraph D).Adj ⟦u⟧ w)).card =
        (Finset.univ.filter (fun w : GQPt D =>
          (gqGraph D).Adj ⟦e₁Vec D⟧ w ∧ (gqGraph D).Adj ⟦v⟧ w)).card := by
      refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← hφe1]; exact φ.map_rel_iff.mpr hw.2.1
        · rw [← hφu]; exact φ.map_rel_iff.mpr hw.2.2
      · intro _ _ _ _ h; exact φ.injective h
      · intro z hz
        rw [Finset.mem_filter] at hz
        refine ⟨φ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, φ.apply_symm_apply z⟩
        · rw [← φ.map_rel_iff, hφe1, φ.apply_symm_apply]; exact hz.2.1
        · rw [← φ.map_rel_iff, hφu, φ.apply_symm_apply]; exact hz.2.2
    rw [hbij]
    have hadj_iff : (gqGraph D).Adj ⟦e₁Vec D⟧ ⟦u⟧ ↔ tr q (u.1 0) = 0 := by
      constructor
      · intro h
        have ht : tr q (H q (e₁Vec D).1 u.1) = tr q (u.1 0) := by
          simp only [H, e₁Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            zero_mul, one_mul, zero_add, add_zero, tr_conj D]
        rw [← ht]; exact h.2
      · intro h
        refine ⟨hne, ?_⟩
        change tr q (H q (e₁Vec D).1 u.1) = 0
        simpa [H, e₁Vec, tr_conj D] using h
    by_cases htr0 : tr q (u.1 0) = 0
    · rw [if_pos (hadj_iff.mpr htr0)]
      exact gq_common_e1_alpha D h0 htr0
    · rw [if_neg (fun h => htr0 (hadj_iff.mp h))]
      exact gq_common_e1_nonadj D htr0

private lemma gq_common (D : GQData E q) (x y : GQPt D) (hne : x ≠ y) :
    (Finset.univ.filter (fun w : GQPt D =>
      (gqGraph D).Adj x w ∧ (gqGraph D).Adj y w)).card =
      if (gqGraph D).Adj x y then q - 1 else q ^ 2 + 1 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_aut_to_e1 D x
  have hne' : (⟦e₁Vec D⟧ : GQPt D) ≠ φ y := by
    rw [← hφ]; exact fun h => hne (φ.injective h)
  have hadj : (gqGraph D).Adj x y ↔ (gqGraph D).Adj ⟦e₁Vec D⟧ (φ y) := by
    rw [← hφ]; exact φ.map_rel_iff.symm
  simp_rw [hadj]
  rw [← gq_common_e1 D (φ y) hne']
  refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, ?_, φ.map_rel_iff.mpr hw.2.2⟩
    rw [← hφ]; exact φ.map_rel_iff.mpr hw.2.1
  · intro _ _ _ _ h; exact φ.injective h
  · intro z hz
    rw [Finset.mem_filter] at hz
    refine ⟨φ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, φ.apply_symm_apply z⟩
    · rw [← φ.map_rel_iff, hφ, φ.apply_symm_apply]; exact hz.2.1
    · rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hz.2.2

/-! #### Chromatic number of `(gqGraph D)ᶜ` equals `q³ + 1` -/

private def EEquiv (u v : IsoVec E q) : Prop :=
  ∃ c : Eˣ, v.1 = fun i => (c : E) * u.1 i

private def ESetoid (E : Type) [Field E] (q : ℕ) : Setoid (IsoVec E q) where
  r := EEquiv
  iseqv := {
    refl := fun u => ⟨1, by ext i; simp⟩
    symm := fun {u v} ⟨c, hc⟩ => ⟨c⁻¹, by ext i; rw [hc, ← mul_assoc]; simp⟩
    trans := fun {u v w} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₂ * c₁, by ext i; rw [h₂, h₁, Units.val_mul, mul_assoc]⟩
  }

private noncomputable instance instFintypeELines : Fintype (Quotient (ESetoid E q)) := Fintype.ofFinite _

private lemma card_ELines (D : GQData E q) :
    Fintype.card (Quotient (ESetoid E q)) = q ^ 3 + 1 := by
  classical
  have hq2 : 2 ≤ q := D.hq2
  have hfib : ∀ y : Quotient (ESetoid E q),
      (Finset.univ.filter (fun u : IsoVec E q =>
        (Quotient.mk (ESetoid E q) u) = y)).card = q ^ 2 - 1 := by
    intro y
    refine Quotient.inductionOn y ?_
    intro u
    have hcardE : Fintype.card Eˣ = q ^ 2 - 1 := by
      rw [Fintype.card_units, D.hcard]
    rw [← hcardE]
    symm
    refine Finset.card_bij
      (fun (c : Eˣ) _ =>
        (⟨fun i => (c : E) * u.1 i, ⟨fun h0 => u.2.1 (by
          ext i; exact (mul_eq_zero.mp (congrFun h0 i)).resolve_left c.ne_zero),
          by rw [Q_smul, u.2.2, mul_zero]⟩⟩ : IsoVec E q)) ?_ ?_ ?_
    · intro c _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Quotient.sound ⟨c⁻¹, by ext i; rw [← mul_assoc]; simp⟩⟩
    · intro c₁ _ c₂ _ h
      obtain ⟨i, hi⟩ : ∃ i, u.1 i ≠ 0 := by
        by_contra hall; push_neg at hall; exact u.2.1 (funext hall)
      exact Units.ext (mul_right_cancel₀ hi (congrFun (congrArg Subtype.val h) i))
    · intro v hv
      obtain ⟨c, hc⟩ := Quotient.exact (Finset.mem_filter.mp hv).2.symm
      exact ⟨c, Finset.mem_univ _, Subtype.ext hc.symm⟩
  have htot : Fintype.card (Quotient (ESetoid E q)) * (q ^ 2 - 1) =
      Fintype.card (IsoVec E q) := by
    calc Fintype.card (Quotient (ESetoid E q)) * (q ^ 2 - 1)
        = ∑ y : Quotient (ESetoid E q),
            (Finset.univ.filter (fun u : IsoVec E q => Quotient.mk (ESetoid E q) u = y)).card := by
          rw [Finset.sum_congr rfl (fun y _ => hfib y)]; simp
      _ = (Finset.univ.biUnion (fun y : Quotient (ESetoid E q) =>
            Finset.univ.filter (fun u : IsoVec E q => Quotient.mk (ESetoid E q) u = y))).card := by
          rw [Finset.card_biUnion]
          intro a _ b _ hab
          exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hab (h1.symm.trans h2))
      _ = Fintype.card (IsoVec E q) := by congr 1; ext u; simp
  rw [card_IsoVec D] at htot
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (by nlinarith : 1 < q ^ 2)) htot

private lemma gqGraph_compl_colorable (D : GQData E q) :
    (gqGraph D)ᶜ.Colorable (q ^ 3 + 1) := by
  classical
  let e : Quotient (ESetoid E q) ≃ Fin (q ^ 3 + 1) :=
    Fintype.equivFinOfCardEq (card_ELines D)
  let π : GQPt D → Quotient (ESetoid E q) :=
    Quotient.lift (fun u => Quotient.mk (ESetoid E q) u) (by
      intro u v ⟨c, hc⟩
      exact Quotient.sound ⟨Units.mk0 ((c : KF D) : E)
        (fun h => c.ne_zero (Subtype.ext h)), hc⟩)
  refine ⟨SimpleGraph.Coloring.mk (e ∘ π) ?_⟩
  intro x y hxy
  refine Quotient.inductionOn₂ x y (fun u v hxy => ?_) hxy
  intro heq
  have hπ : π ⟦u⟧ = π ⟦v⟧ := e.injective heq
  obtain ⟨c, hc⟩ := Quotient.exact hπ
  have hortho : tr q (H q u.1 v.1) = 0 := by
    rw [hc, H_smul_right, show H q u.1 u.1 = Q q u.1 from rfl, u.2.2, mul_zero, tr_zero D]
  exact hxy.2 ⟨hxy.1, hortho⟩

private lemma gq_clique_card_le (D : GQData E q) (S : Finset (GQPt D))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (gqGraph D).Adj x y) :
    S.card ≤ q + 1 := by
  classical
  have hq2 : 2 ≤ q := D.hq2
  let U : Finset (IsoVec E q) := Finset.univ.filter (fun u => (⟦u⟧ : GQPt D) ∈ S)
  have hU_ortho : ∀ u ∈ U, ∀ v ∈ U, tr q (H q u.1 v.1) = 0 := by
    intro u hu v hv
    have huS : (⟦u⟧ : GQPt D) ∈ S := (Finset.mem_filter.mp hu).2
    have hvS : (⟦v⟧ : GQPt D) ∈ S := (Finset.mem_filter.mp hv).2
    by_cases heq : (⟦u⟧ : GQPt D) = ⟦v⟧
    · obtain ⟨c, hc⟩ := Quotient.exact heq
      rw [hc, H_smul_right, show H q u.1 u.1 = Q q u.1 from rfl, u.2.2, mul_zero, tr_zero D]
    · exact (hS _ huS _ hvS heq).2
  letI : Algebra (KF D) E := (KF D).subtype.toAlgebra
  let W : Submodule (KF D) (Vec E) :=
    Submodule.span (KF D) (U.image Subtype.val : Set (Vec E))
  have hW_ortho : ∀ w₁ ∈ W, ∀ w₂ ∈ W, tr q (H q w₁ w₂) = 0 := by
    intro w₁ hw₁ w₂ hw₂
    induction hw₁ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      induction hw₂ using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        exact hU_ortho u hu v hv
      | zero => simp [H, conj_zero D, tr_zero D]
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [H_add_right D, tr_add D, ih₁, ih₂, add_zero]
      | smul c y _ ih =>
        have hsm : c • y = fun i => (c : E) * y i := rfl
        rw [hsm, H_smul_right, show conj q (c : E) = c from c.2, tr_mul_KF D c.2, ih, mul_zero]
    | zero => simp [H, tr_zero D]
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [H_add_left, tr_add D, ih₁, ih₂, add_zero]
    | smul c x _ ih =>
      have hsm : c • x = fun i => (c : E) * x i := rfl
      rw [hsm, H_smul_left, tr_mul_KF D c.2, ih, mul_zero]
  have hW_Q : ∀ w ∈ W, Q q w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact u.2.2
    | zero => simp [Q, H, conj_zero D]
    | add x y hx hy ihx ihy =>
      rw [Q_add D, ihx, ihy, hW_ortho x hx y hy, add_zero, add_zero]
    | smul c x _ ih =>
      have hsm : c • x = fun i => (c : E) * x i := rfl
      rw [hsm, Q_smul, ih, mul_zero]
  let W0 : Finset W := Finset.univ.filter (fun w : W => w.1 0 = 0)
  have hW0_inj : ∀ w₁ ∈ W0, ∀ w₂ ∈ W0, w₁.1 1 = w₂.1 1 → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ h1
    have h01 : w₁.1 0 = 0 := (Finset.mem_filter.mp hw₁).2
    have h02 : w₂.1 0 = 0 := (Finset.mem_filter.mp hw₂).2
    have h21 : w₁.1 2 = 0 := by
      have hQ := hW_Q w₁.1 w₁.2
      simp only [Q, H, h01, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
      exact (mul_eq_zero.mp hQ).elim id (fun hc => by
        have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
    have h22 : w₂.1 2 = 0 := by
      have hQ := hW_Q w₂.1 w₂.2
      simp only [Q, H, h02, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
      exact (mul_eq_zero.mp hQ).elim id (fun hc => by
        have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
    apply Subtype.ext; ext i; fin_cases i
    · exact h01.trans h02.symm
    · exact h1
    · exact h21.trans h22.symm
  have hW_card : Fintype.card W ≤ q ^ 2 := by
    by_cases hW0_eq : W0.card = q ^ 2
    · have hsurj : ∀ y : E, ∃ w ∈ W0, w.1 1 = y := by
        have him : (W0.image (fun w : W => w.1 1)).card = Fintype.card E := by
          rw [Finset.card_image_of_injOn (fun a ha b hb h => hW0_inj a ha b hb h), hW0_eq, D.hcard]
        have hfull : W0.image (fun w : W => w.1 1) = Finset.univ :=
          Finset.eq_univ_of_card _ him
        intro y
        have hy : y ∈ W0.image (fun w : W => w.1 1) := by rw [hfull]; exact Finset.mem_univ y
        exact Finset.mem_image.mp hy
      have hall0 : ∀ w : W, w ∈ W0 := by
        intro w
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hw0
        obtain ⟨z, hz⟩ := exists_tr_ne_zero D
        obtain ⟨w', hw', hw'1⟩ := hsurj (conj q ((w.1 0)⁻¹ * z))
        have h0' : w'.1 0 = 0 := (Finset.mem_filter.mp hw').2
        have h2' : w'.1 2 = 0 := by
          have hQ := hW_Q w'.1 w'.2
          simp only [Q, H, h0', zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
          exact (mul_eq_zero.mp hQ).elim id (fun hc => by
            have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
        have hortho := hW_ortho w.1 w.2 w'.1 w'.2
        simp only [H, h0', h2', conj_zero D, mul_zero, add_zero, hw'1, conj_conj D,
          mul_inv_cancel_left₀ hw0] at hortho
        exact hz hortho
      have hsub : (Finset.univ : Finset W) ⊆ W0 := fun w _ => hall0 w
      calc Fintype.card W = (Finset.univ : Finset W).card := rfl
        _ ≤ W0.card := Finset.card_le_card hsub
        _ = q ^ 2 := hW0_eq
    · by_cases hW0_triv : ∀ w ∈ W0, w = 0
      · have hinj : Function.Injective (fun w : W => w.1 0) := by
          intro w₁ w₂ h
          have hd : w₁ - w₂ ∈ W0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sub_eq_zero.mpr h]⟩
          exact sub_eq_zero.mp (hW0_triv _ hd)
        calc Fintype.card W ≤ Fintype.card E := Fintype.card_le_of_injective _ hinj
          _ = q ^ 2 := D.hcard
      · push_neg at hW0_triv
        obtain ⟨w₀, hw₀, hw₀_ne⟩ := hW0_triv
        have hw₀0 : w₀.1 0 = 0 := (Finset.mem_filter.mp hw₀).2
        have hw₀2 : w₀.1 2 = 0 := by
          have hQ := hW_Q w₀.1 w₀.2
          simp only [Q, H, hw₀0, zero_mul, conj_zero D, mul_zero, add_zero, zero_add] at hQ
          exact (mul_eq_zero.mp hQ).elim id (fun hc => by
            have := congrArg (conj (E := E) q) hc; rwa [conj_conj D, conj_zero D] at this)
        have hw₀1 : w₀.1 1 ≠ 0 := by
          intro h1; apply hw₀_ne; apply Subtype.ext; ext i; fin_cases i <;> assumption
        have hW0_le : W0.card ≤ q := by
          have hall : ∀ w ∈ W0, ∃ c : KF D, w = c • w₀ := by
            intro w hw
            by_contra hnot
            have hli : ∀ c : KF D, w.1 1 ≠ (c : E) * w₀.1 1 := by
              intro c hc
              apply hnot; refine ⟨c, ?_⟩
              exact hW0_inj w hw (c • w₀)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  change (c : E) * w₀.1 0 = 0; rw [hw₀0, mul_zero]⟩) hc
            have hW0_ge : q ^ 2 ≤ W0.card := by
              let φ : KF D × KF D → W := fun ab => ab.1 • w₀ + ab.2 • w
              have hφ_mem : ∀ ab, φ ab ∈ W0 := fun ab =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  change (ab.1 : E) * w₀.1 0 + (ab.2 : E) * w.1 0 = 0
                  rw [hw₀0, (Finset.mem_filter.mp hw).2, mul_zero, mul_zero, add_zero]⟩
              have hφ_inj : Function.Injective φ := by
                intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
                have h1 : (a₁ : E) * w₀.1 1 + (b₁ : E) * w.1 1 =
                    (a₂ : E) * w₀.1 1 + (b₂ : E) * w.1 1 :=
                  congrFun (congrArg Subtype.val h) 1
                by_cases hb : b₁ = b₂
                · subst hb
                  have ha : (a₁ : E) * w₀.1 1 = (a₂ : E) * w₀.1 1 := by
                    linear_combination h1
                  exact Prod.ext (Subtype.ext (mul_right_cancel₀ hw₀1 ha)) rfl
                · exfalso
                  have hbd : ((b₁ : E) - b₂) ≠ 0 :=
                    fun h0 => hb (Subtype.ext (sub_eq_zero.mp h0))
                  let c : KF D := ⟨-((a₁ : E) - a₂) * ((b₁ : E) - b₂)⁻¹,
                    (KF D).mul_mem ((KF D).neg_mem ((KF D).sub_mem a₁.2 a₂.2))
                      ((KF D).inv_mem ((KF D).sub_mem b₁.2 b₂.2))⟩
                  apply hli c
                  have : ((b₁ : E) - b₂) * w.1 1 = -(((a₁ : E) - a₂) * w₀.1 1) := by
                    linear_combination h1
                  calc w.1 1 = ((b₁ : E) - b₂)⁻¹ * (((b₁ : E) - b₂) * w.1 1) := by
                          rw [inv_mul_cancel_left₀ hbd]
                    _ = ((b₁ : E) - b₂)⁻¹ * -(((a₁ : E) - a₂) * w₀.1 1) := by rw [this]
                    _ = (c : E) * w₀.1 1 := by simp [c]; ring
              calc q ^ 2 = Fintype.card (KF D × KF D) := by
                    rw [Fintype.card_prod, card_KF D, sq]
                _ = (Finset.univ.image φ).card := by
                    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
                _ ≤ W0.card := Finset.card_le_card (by
                    intro z hz; obtain ⟨ab, _, rfl⟩ := Finset.mem_image.mp hz; exact hφ_mem ab)
            have hW0_le_E : W0.card ≤ q ^ 2 := by
              calc W0.card = (W0.image (fun z : W => z.1 1)).card :=
                    (Finset.card_image_of_injOn (fun a ha b hb h => hW0_inj a ha b hb h)).symm
                _ ≤ Fintype.card E := Finset.card_le_univ _
                _ = q ^ 2 := D.hcard
            exact hW0_eq (le_antisymm hW0_le_E hW0_ge)
          have hsub : W0 ⊆ Finset.univ.image (fun c : KF D => c • w₀) := by
            intro w hw; obtain ⟨c, rfl⟩ := hall w hw
            exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
          calc W0.card ≤ (Finset.univ.image (fun c : KF D => c • w₀)).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset (KF D)).card := Finset.card_image_le
            _ = q := by rw [Finset.card_univ, card_KF D]
        let im0 : Finset E := Finset.univ.filter (fun x : E => tr q (w₀.1 1 * conj q x) = 0)
        have him0_card : im0.card = q := card_tr_mul_conj_fiber D hw₀1 0 (KF D).zero_mem
        have hmem_im : ∀ w : W, w.1 0 ∈ im0 := by
          intro w
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hortho := hW_ortho w₀.1 w₀.2 w.1 w.2
          simpa [H, hw₀0, hw₀2] using hortho
        have hfib_le : ∀ x ∈ im0,
            (Finset.univ.filter (fun w : W => w.1 0 = x)).card ≤ W0.card := by
          intro x _
          by_cases hne : (Finset.univ.filter (fun w : W => w.1 0 = x)).Nonempty
          · obtain ⟨w₁, hw₁⟩ := hne
            have hw₁0 : w₁.1 0 = x := (Finset.mem_filter.mp hw₁).2
            calc (Finset.univ.filter (fun w : W => w.1 0 = x)).card
                = ((Finset.univ.filter (fun w : W => w.1 0 = x)).image (fun w => w - w₁)).card :=
                  (Finset.card_image_of_injective _ (fun a b h => sub_left_inj.mp h)).symm
              _ ≤ W0.card := Finset.card_le_card (by
                  intro z hz
                  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    change w.1 0 - w₁.1 0 = 0
                    rw [(Finset.mem_filter.mp hw).2, hw₁0, sub_self]⟩)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le _
        calc Fintype.card W
            = (Finset.univ : Finset W).card := rfl
          _ = ∑ x ∈ im0, (Finset.univ.filter (fun w : W => w.1 0 = x)).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext w
                simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
                exact ⟨w.1 0, hmem_im w, rfl⟩
              · intro a _ b _ hab
                exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hab (h1.symm.trans h2))
          _ ≤ ∑ _x ∈ im0, W0.card := Finset.sum_le_sum hfib_le
          _ = im0.card * W0.card := by simp
          _ ≤ q * q := by rw [him0_card]; exact Nat.mul_le_mul_left q hW0_le
          _ = q ^ 2 := (sq q).symm
  have hU_le : U.card ≤ q ^ 2 - 1 := by
    have hsub : U.image (fun u : IsoVec E q => u.1) ⊆
        (Finset.univ.filter (fun w : W => w ≠ 0)).image Subtype.val := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have huW : u.1 ∈ W := Submodule.subset_span (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      exact Finset.mem_image.mpr ⟨⟨u.1, huW⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => u.2.1 (congrArg Subtype.val h)⟩, rfl⟩
    have hcard0 : (Finset.univ.filter (fun w : W => w ≠ 0)).card = Fintype.card W - 1 := by
      have : Finset.univ.filter (fun w : W => w ≠ 0) = (Finset.univ : Finset W).erase 0 := by
        ext w; simp [and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    calc U.card = (U.image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((Finset.univ.filter (fun w : W => w ≠ 0)).image Subtype.val).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun w : W => w ≠ 0)).card := Finset.card_image_le
      _ = Fintype.card W - 1 := hcard0
      _ ≤ q ^ 2 - 1 := Nat.sub_le_sub_right hW_card 1
  have hmul := card_GQPt_filter_mul D (fun x => x ∈ S)
  have hSfilt : (Finset.univ.filter (fun x : GQPt D => x ∈ S)).card = S.card := by
    congr 1; ext x; simp
  rw [hSfilt] at hmul
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  have hle : S.card * (q - 1) ≤ (q + 1) * (q - 1) := by
    rw [hmul, ← hfac]; exact hU_le
  exact Nat.le_of_mul_le_mul_right hle (by omega)

private lemma gqGraph_compl_chromaticNumber (D : GQData E q) :
    (gqGraph D)ᶜ.chromaticNumber = ((q ^ 3 + 1 : ℕ) : ℕ∞) := by
  classical
  have hcol := gqGraph_compl_colorable D
  have hle : (gqGraph D)ᶜ.chromaticNumber ≤ ((q ^ 3 + 1 : ℕ) : ℕ∞) :=
    hcol.chromaticNumber_le
  have hge : ((q ^ 3 + 1 : ℕ) : ℕ∞) ≤ (gqGraph D)ᶜ.chromaticNumber := by
    by_contra hlt
    push_neg at hlt
    have hne : (gqGraph D)ᶜ.chromaticNumber ≠ ⊤ := ne_top_of_lt hlt
    set m := (gqGraph D)ᶜ.chromaticNumber.toNat
    have hm_eq : (m : ℕ∞) = (gqGraph D)ᶜ.chromaticNumber := ENat.coe_toNat hne
    have hm_lt : m < q ^ 3 + 1 := by
      have : (m : ℕ∞) < ((q ^ 3 + 1 : ℕ) : ℕ∞) := hm_eq.symm ▸ hlt
      exact_mod_cast this
    have hm_col : (gqGraph D)ᶜ.Colorable m := by
      rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hm_eq]
    obtain ⟨c⟩ := hm_col
    have hclass : ∀ col : Fin m,
        (Finset.univ.filter (fun x : GQPt D => c x = col)).card ≤ q + 1 := by
      intro col
      apply gq_clique_card_le D
      intro x hx y hy hxy
      have hcx : c x = col := (Finset.mem_filter.mp hx).2
      have hcy : c y = col := (Finset.mem_filter.mp hy).2
      by_contra hnot
      exact c.valid (show (gqGraph D)ᶜ.Adj x y from ⟨hxy, hnot⟩) (hcx.trans hcy.symm)
    have hsum : Fintype.card (GQPt D) ≤ m * (q + 1) := by
      calc Fintype.card (GQPt D)
          = (Finset.univ : Finset (GQPt D)).card := rfl
        _ = ∑ col : Fin m, (Finset.univ.filter (fun x : GQPt D => c x = col)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext x; simp
            · intro a _ b _ hab
              exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hab (h1.symm.trans h2))
        _ ≤ ∑ _col : Fin m, (q + 1) := Finset.sum_le_sum (fun col _ => hclass col)
        _ = m * (q + 1) := by simp
    rw [card_GQPt D] at hsum
    have : q ^ 3 + 1 ≤ m := Nat.le_of_mul_le_mul_right hsum (by omega)
    omega
  exact le_antisymm hle hge

/-! #### Spectral projection and Euclidean embedding into `ℝ^(q³ - q² + q)` -/

private lemma gq_embedding (D : GQData E q) :
    ∃ x : Fin ((q ^ 3 + 1) * (q + 1)) → Point (q ^ 3 - q ^ 2 + q),
      Separated x ∧
        (contactGraph x).chromaticNumber = ((q ^ 3 + 1 : ℕ) : ℕ∞) := by
  classical
  have hq2 : 2 ≤ q := D.hq2
  set X := GQPt D
  have hcardX : Fintype.card X = (q ^ 3 + 1) * (q + 1) := card_GQPt D
  let A : Matrix X X ℝ := Matrix.of (fun x y => if (gqGraph D).Adj x y then 1 else 0)
  let J : Matrix X X ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have hA_symm : A.transpose = A := by
    ext x y
    simp only [Matrix.transpose_apply, Matrix.of_apply, A]
    by_cases h : (gqGraph D).Adj y x
    · rw [if_pos h, if_pos ((gqGraph D).symm.symm _ _ h)]
    · rw [if_neg h, if_neg (fun h' => h ((gqGraph D).symm.symm _ _ h'))]
  have hJ_symm : J.transpose = J := by ext x y; rfl
  have hAJ : A * J = ((q : ℝ) * ((q : ℝ) ^ 2 + 1)) • J := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, J, A, Matrix.of_apply, mul_one]
    rw [Finset.sum_boole]
    have hdeg := gq_deg D x
    exact_mod_cast hdeg
  have hJA : J * A = ((q : ℝ) * ((q : ℝ) ^ 2 + 1)) • J := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, hA_symm, hJ_symm, hAJ,
      Matrix.transpose_smul, hJ_symm]
  have hJJ : J * J = (((q : ℝ) ^ 3 + 1) * ((q : ℝ) + 1)) • J := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast hcardX
  have hAA : A * A =
      (((q : ℝ) - 1) - ((q : ℝ) ^ 2 + 1)) • A +
      (((q : ℝ) * ((q : ℝ) ^ 2 + 1)) - ((q : ℝ) ^ 2 + 1)) • (1 : Matrix X X ℝ) +
      ((q : ℝ) ^ 2 + 1) • J := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, J, A, Matrix.of_apply, mul_one]
    have hsum : (∑ w : X,
        (if (gqGraph D).Adj x w then (1 : ℝ) else 0) *
        (if (gqGraph D).Adj w y then (1 : ℝ) else 0)) =
        ((Finset.univ.filter (fun w : X =>
          (gqGraph D).Adj x w ∧ (gqGraph D).Adj y w)).card : ℝ) := by
      have : ∀ w : X,
          (if (gqGraph D).Adj x w then (1 : ℝ) else 0) *
          (if (gqGraph D).Adj w y then (1 : ℝ) else 0) =
          if (gqGraph D).Adj x w ∧ (gqGraph D).Adj y w then 1 else 0 := by
        intro w
        by_cases h1 : (gqGraph D).Adj x w <;> by_cases h2 : (gqGraph D).Adj y w
        · simp [h1, (gqGraph D).symm.symm _ _ h2, h2]
        · have h2' : ¬ (gqGraph D).Adj w y := fun h => h2 ((gqGraph D).symm.symm _ _ h)
          simp [h1, h2, h2']
        · simp [h1, h2]
        · simp [h1, h2]
      simp_rw [this, Finset.sum_boole]
    rw [hsum]
    by_cases hxy : x = y
    · subst hxy
      have hnir : ¬ (gqGraph D).Adj x x := (gqGraph D).loopless.irrefl x
      have hfilt : (Finset.univ.filter (fun w : X =>
          (gqGraph D).Adj x w ∧ (gqGraph D).Adj x w)).card = q * (q ^ 2 + 1) := by
        simpa [and_self] using gq_deg D x
      rw [hfilt, if_neg hnir, if_pos rfl]
      push_cast; ring
    · have hc := gq_common D x y hxy
      by_cases hadj : (gqGraph D).Adj x y
      · rw [if_pos hadj] at hc
        rw [hc, if_pos hadj, if_neg hxy]
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      · rw [if_neg hadj] at hc
        rw [hc, if_neg hadj, if_neg hxy]
        push_cast; ring
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1R : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  let cI : ℝ := ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1))
  let cA : ℝ := -1 / ((q : ℝ) * ((q : ℝ) + 1))
  let cJ : ℝ := 1 / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)
  let P : Matrix X X ℝ := cI • (1 : Matrix X X ℝ) + cA • A + cJ • J
  have hP_symm : P.transpose = P := by
    simp only [P, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      hA_symm, hJ_symm]
  have hP_idem : P * P = P := by
    have hexp : P * P =
        (cI * cI) • (1 : Matrix X X ℝ) +
        (cI * cA + cA * cI) • A +
        (cI * cJ + cJ * cI) • J +
        (cA * cA) • (A * A) +
        (cA * cJ) • (A * J) +
        (cJ * cA) • (J * A) +
        (cJ * cJ) • (J * J) := by
      ext x y
      simp only [P, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, hAA, hAJ, hJA, hJJ]
    have hcoeffI : cI * cI + cA * cA * (((q : ℝ) * ((q : ℝ) ^ 2 + 1)) - ((q : ℝ) ^ 2 + 1)) = cI := by
      simp only [cI, cA]; field_simp; ring
    have hcoeffA : (cI * cA + cA * cI) + cA * cA * (((q : ℝ) - 1) - ((q : ℝ) ^ 2 + 1)) = cA := by
      simp only [cI, cA]; field_simp; ring
    have hcoeffJ : (cI * cJ + cJ * cI) + cA * cA * ((q : ℝ) ^ 2 + 1) +
        cA * cJ * ((q : ℝ) * ((q : ℝ) ^ 2 + 1)) +
        cJ * cA * ((q : ℝ) * ((q : ℝ) ^ 2 + 1)) +
        cJ * cJ * (((q : ℝ) ^ 3 + 1) * ((q : ℝ) + 1)) = cJ := by
      simp only [cI, cA, cJ]; field_simp; ring
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, P]
    linear_combination
      (1 : Matrix X X ℝ) x y * hcoeffI + A x y * hcoeffA + J x y * hcoeffJ
  have hg_cast : ((q ^ 3 - q ^ 2 + q : ℕ) : ℝ) = (q : ℝ) ^ 3 - (q : ℝ) ^ 2 + (q : ℝ) := by
    have hle : q ^ 2 ≤ q ^ 3 := by nlinarith
    rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
  have hP_trace : P.trace = ((q ^ 3 - q ^ 2 + q : ℕ) : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    have hdiag : ∀ x : X, P x x = cI + cJ := by
      intro x
      simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        mul_one, J, Matrix.of_apply, A, if_neg ((gqGraph D).loopless.irrefl x), mul_zero, add_zero]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, hcardX, nsmul_eq_mul]
    rw [hg_cast]
    simp only [cI, cJ]
    push_cast
    field_simp
    ring
  let eqE : EuclideanSpace ℝ X ≃ₗ[ℝ] (X → ℝ) := WithLp.linearEquiv 2 ℝ (X → ℝ)
  let T : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X :=
    eqE.symm.toLinearMap.comp ((Matrix.toLin' P).comp eqE.toLinearMap)
  have hT_idem : ∀ u, T (T u) = T u := by
    intro u
    change eqE.symm (P.mulVec (eqE (eqE.symm (P.mulVec (eqE u))))) = eqE.symm (P.mulVec (eqE u))
    rw [eqE.apply_symm_apply, Matrix.mulVec_mulVec, hP_idem]
  have hT_proj : LinearMap.IsProj (LinearMap.range T) T :=
    { map_mem := fun u => LinearMap.mem_range_self T u
      map_id := fun u ⟨v, hv⟩ => by rw [← hv]; exact hT_idem v }
  have hT_trace : LinearMap.trace ℝ (EuclideanSpace ℝ X) T = P.trace := by
    have h := LinearMap.trace_conj' (Matrix.toLin' P) eqE.symm
    simpa [T, LinearEquiv.conj_apply, LinearMap.comp_assoc] using h
  have hdim : Module.finrank ℝ (LinearMap.range T) = q ^ 3 - q ^ 2 + q := by
    have htr := hT_proj.trace
    rw [hT_trace, hP_trace] at htr
    exact Nat.cast_injective htr.symm
  let W := LinearMap.range T
  let b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  let reidx : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ₗᵢ[ℝ] Point (q ^ 3 - q ^ 2 + q) :=
    LinearIsometryEquiv.mk
      { toFun := fun v => WithLp.toLp 2 (fun j => v (finCongr hdim.symm j))
        invFun := fun v => WithLp.toLp 2 (fun j => v (finCongr hdim j))
        left_inv := fun v => by ext j; simp
        right_inv := fun v => by ext j; simp
        map_add' := fun u v => by ext j; rfl
        map_smul' := fun r v => by ext j; rfl }
      (fun v => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Fintype.sum_equiv (finCongr hdim.symm) _ _ (fun _ => rfl))
  let isoW : W ≃ₗᵢ[ℝ] Point (q ^ 3 - q ^ 2 + q) := b.repr.trans reidx
  let yEmb : X → Point (q ^ 3 - q ^ 2 + q) := fun x =>
    isoW ⟨T (WithLp.toLp 2 (Pi.single x (1 : ℝ))), LinearMap.mem_range_self T _⟩
  have hT_selfAdj : ∀ u v : EuclideanSpace ℝ X, ⟪T u, v⟫ = ⟪u, T v⟫ := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    have h1 : ∀ x, (T u) x = ∑ z, P x z * u z := fun x => rfl
    have h2 : ∀ z, (T v) z = ∑ x, P z x * v x := fun z => rfl
    simp_rw [h1, h2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun x _ => ?_))
    have hsym : P x z = P z x := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hP_symm z) x
    rw [hsym]; ring
  have hinner : ∀ x₁ x₂ : X, ⟪yEmb x₁, yEmb x₂⟫ = P x₁ x₂ := by
    intro x₁ x₂
    simp only [yEmb, LinearIsometryEquiv.inner_map_map]
    change ⟪T (WithLp.toLp 2 (Pi.single x₁ (1 : ℝ))),
      T (WithLp.toLp 2 (Pi.single x₂ (1 : ℝ)))⟫ = P x₁ x₂
    rw [hT_selfAdj, hT_idem]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Finset.sum_eq_single x₁]
    · rw [Pi.single_eq_same, mul_one]
      change ∑ z, P x₁ z * (Pi.single (M := fun _ => ℝ) x₂ (1 : ℝ) z) = P x₁ x₂
      rw [Finset.sum_eq_single x₂]
      · simp
      · intro z _ hz; simp [Pi.single_eq_of_ne hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      rw [Pi.single_eq_of_ne hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdist_sq : ∀ x₁ x₂ : X, x₁ ≠ x₂ →
      ‖yEmb x₁ - yEmb x₂‖ ^ 2 =
        if (gqGraph D).Adj x₁ x₂ then
          2 / ((q : ℝ) + 1)
        else
          2 * ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1)) := by
    intro x₁ x₂ hne
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hinner x₁ x₁, hinner x₂ x₂, hinner x₁ x₂]
    have hP11 : P x₁ x₁ = cI + cJ := by
      simp [P, A, J, if_neg ((gqGraph D).loopless.irrefl x₁)]
    have hP22 : P x₂ x₂ = cI + cJ := by
      simp [P, A, J, if_neg ((gqGraph D).loopless.irrefl x₂)]
    rw [hP11, hP22]
    by_cases hadj : (gqGraph D).Adj x₁ x₂
    · have hP12 : P x₁ x₂ = cA + cJ := by
        simp [P, A, J, Matrix.one_apply_ne hne, hadj]
      rw [hP12, if_pos hadj]
      simp only [cI, cA]; field_simp; ring
    · have hP12 : P x₁ x₂ = cJ := by
        simp [P, A, J, Matrix.one_apply_ne hne, hadj]
      rw [hP12, if_neg hadj]
      simp only [cI]; field_simp; ring
  let scale : ℝ := Real.sqrt (((q : ℝ) * ((q : ℝ) + 1)) / (2 * ((q : ℝ) - 1)))
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hscale_pos : 0 < scale := Real.sqrt_pos.mpr (by positivity)
  have hscale_sq : scale ^ 2 = ((q : ℝ) * ((q : ℝ) + 1)) / (2 * ((q : ℝ) - 1)) :=
    Real.sq_sqrt (by positivity)
  let eFin : Fin ((q ^ 3 + 1) * (q + 1)) ≃ X := (Fintype.equivFinOfCardEq hcardX).symm
  let xFin : Fin ((q ^ 3 + 1) * (q + 1)) → Point (q ^ 3 - q ^ 2 + q) :=
    fun i => scale • yEmb (eFin i)
  have hdist_final : ∀ i j, i ≠ j →
      dist (xFin i) (xFin j) ^ 2 =
        if (gqGraph D).Adj (eFin i) (eFin j) then
          (q : ℝ) / ((q : ℝ) - 1)
        else 1 := by
    intro i j hij
    have hne : eFin i ≠ eFin j := fun h => hij (eFin.injective h)
    rw [dist_eq_norm, show xFin i - xFin j = scale • (yEmb (eFin i) - yEmb (eFin j)) from
      (smul_sub _ _ _).symm, norm_smul, Real.norm_of_nonneg (le_of_lt hscale_pos),
      mul_pow, hscale_sq, hdist_sq (eFin i) (eFin j) hne]
    by_cases hadj : (gqGraph D).Adj (eFin i) (eFin j)
    · rw [if_pos hadj, if_pos hadj]; field_simp
    · rw [if_neg hadj, if_neg hadj]; field_simp
  have hsep : Separated xFin := by
    intro i j hij
    have hsq := hdist_final i j hij
    have hge1 : 1 ≤ dist (xFin i) (xFin j) ^ 2 := by
      rw [hsq]
      split_ifs
      · rw [one_le_div hqm1]; linarith
      · exact le_rfl
    nlinarith [dist_nonneg (x := xFin i) (y := xFin j)]
  have hiso : contactGraph xFin ≃g (gqGraph D)ᶜ := by
    refine ⟨eFin, ?_⟩
    intro i j
    constructor
    · intro ⟨hne, hnotadj⟩
      have hij : i ≠ j := fun h => hne (congrArg eFin h)
      refine ⟨hij, ?_⟩
      have hsq := hdist_final i j hij
      rw [if_neg hnotadj] at hsq
      nlinarith [dist_nonneg (x := xFin i) (y := xFin j)]
    · intro ⟨hij, hd1⟩
      have hne : eFin i ≠ eFin j := fun h => hij (eFin.injective h)
      refine ⟨hne, ?_⟩
      intro hadj
      have hsq := hdist_final i j hij
      rw [if_pos hadj, hd1, one_pow] at hsq
      have hgt : (1 : ℝ) < (q : ℝ) / ((q : ℝ) - 1) := by
        rw [one_lt_div hqm1]; linarith
      linarith
  have hchrom : (contactGraph xFin).chromaticNumber = ((q ^ 3 + 1 : ℕ) : ℕ∞) := by
    have h1 : (contactGraph xFin).chromaticNumber ≤ (gqGraph D)ᶜ.chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom hiso.toHom
    have h2 : (gqGraph D)ᶜ.chromaticNumber ≤ (contactGraph xFin).chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom hiso.symm.toHom
    rw [le_antisymm h1 h2, gqGraph_compl_chromaticNumber D]
  exact ⟨xFin, hsep, hchrom⟩

end GQ

end OMA.Proof_mo_184908

theorem OMA.solution : type_of% @OMA.S_mo_184908.main := by
  refine ⟨?_, ?_⟩
  · intro d m hd hH n x hx
    exact OMA.Proof_mo_184908.hemisphere_colorable_aux d m hd hH n x hx
  · intro q hq
    rw [isPrimePow_def] at hq
    obtain ⟨p, k, hp, hk, rfl⟩ := hq
    haveI : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
    let E := GaloisField p (2 * k)
    letI : Fintype E := Fintype.ofFinite E
    letI : DecidableEq E := Classical.decEq E
    have hD : OMA.Proof_mo_184908.GQData E (p ^ k) := {
      hq2 := by
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
      hcard := by
        have hnat := GaloisField.card p (2 * k) (by omega)
        rw [Nat.card_eq_fintype_card] at hnat
        change Fintype.card (GaloisField p (2 * k)) = (p ^ k) ^ 2
        rw [hnat, ← pow_mul, mul_comm]
      hadd := fun x y => by rw [add_pow_char_pow]
    }
    exact OMA.Proof_mo_184908.gq_embedding hD
