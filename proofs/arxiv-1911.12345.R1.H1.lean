import OMAReductions.R_arxiv_1911_12345_R1

-- Step arxiv-1911.12345.R1.H1: hypothesis H1 of reduction arxiv-1911.12345.R1
-- Credit: @MatthewTomas
-- H1 := ∀ (K : Type) [Field K] (V : Type) [Fintype V] (G : SimpleGraph V), IsPerfectGraph G →
--   IsGeneratedByQuadraticBinomials (toricIdeal K G) →
--     ¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G

namespace OMA.P_arxiv_1911_12345_R1_H1

open OMA.S_arxiv_1911_12345 MvPolynomial SimpleGraph
open scoped Classical

/-! ### Section 1: Master isolated-monomial toric obstruction lemma -/

private noncomputable def setDeg {V : Type} {G : SimpleGraph V} (S : StableSet G) :
    Option V →₀ ℕ :=
  Finsupp.single none 1 + ∑ v ∈ S.1, Finsupp.single (some v) 1

private noncomputable def mdeg {V : Type} {G : SimpleGraph V} (m : StableSet G →₀ ℕ) :
    Option V →₀ ℕ :=
  m.sum fun S k => k • setDeg S

private lemma setDeg_none {V : Type} {G : SimpleGraph V} (S : StableSet G) :
    setDeg S none = 1 := by
  simp [setDeg]

private lemma setDeg_some {V : Type} {G : SimpleGraph V} (S : StableSet G) (v : V) :
    setDeg S (some v) = if v ∈ S.1 then 1 else 0 := by
  simp only [setDeg, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add,
    Finsupp.finsetSum_apply, Option.some.injEq]
  by_cases hv : v ∈ S.1
  · rw [if_pos hv, Finset.sum_eq_single v]
    · simp
    · intro b _ hbv; simp [hbv]
    · intro h; exact absurd hv h
  · rw [if_neg hv, Finset.sum_eq_zero]
    intro b hb
    have hbv : b ≠ v := fun h => hv (h ▸ hb)
    simp [hbv]

private lemma mdeg_zero {V : Type} {G : SimpleGraph V} :
    mdeg (0 : StableSet G →₀ ℕ) = 0 := by
  simp [mdeg]

private lemma mdeg_add {V : Type} {G : SimpleGraph V} (m₁ m₂ : StableSet G →₀ ℕ) :
    mdeg (m₁ + m₂) = mdeg m₁ + mdeg m₂ := by
  unfold mdeg
  exact Finsupp.sum_add_index' (fun _ => zero_nsmul _) (fun _ _ _ => add_nsmul _ _ _)

private lemma mdeg_single {V : Type} {G : SimpleGraph V} (S : StableSet G) (k : ℕ) :
    mdeg (Finsupp.single S k) = k • setDeg S := by
  unfold mdeg
  exact Finsupp.sum_single_index (zero_nsmul _)

private lemma mdeg_finset_sum {V ι : Type} {G : SimpleGraph V} (s : Finset ι)
    (f : ι → StableSet G →₀ ℕ) :
    mdeg (∑ i ∈ s, f i) = ∑ i ∈ s, mdeg (f i) := by
  induction s using Finset.induction with
  | empty => simp [mdeg_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, mdeg_add, ih, Finset.sum_insert ha]

private lemma mdeg_none {V : Type} {G : SimpleGraph V} (m : StableSet G →₀ ℕ) :
    mdeg m none = m.sum (fun _ k => k) := by
  unfold mdeg
  rw [Finsupp.sum, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [setDeg_none]

private lemma mdeg_some {V : Type} {G : SimpleGraph V} (m : StableSet G →₀ ℕ) (v : V) :
    mdeg m (some v) = m.sum (fun S k => if v ∈ S.1 then k else 0) := by
  unfold mdeg
  rw [Finsupp.sum, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul, setDeg_some]
  split_ifs <;> ring

private lemma prod_X_eq_monomial {V K : Type} [Field K] (s : Finset V) :
    (∏ v ∈ s, (X (some v) : MvPolynomial (Option V) K)) =
      monomial (∑ v ∈ s, Finsupp.single (some v) 1) (1 : K) := by
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul,
      one_mul]

private lemma toricMap_X {K V : Type} [Field K] [Fintype V] (G : SimpleGraph V) (S : StableSet G) :
    toricMap K G (X S) = monomial (setDeg S) (1 : K) := by
  unfold toricMap setDeg
  rw [aeval_X, prod_X_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]

private lemma monomial_pow_one {σ K : Type} [Field K] (d : σ →₀ ℕ) (k : ℕ) :
    (monomial d (1 : K)) ^ k = monomial (k • d) (1 : K) := by
  induction k with
  | zero => simp [MvPolynomial.monomial_zero']
  | succ k ih =>
    rw [pow_succ, ih, MvPolynomial.monomial_mul, one_mul, succ_nsmul]

private lemma toricMap_monomial_one {K V : Type} [Field K] [Fintype V] (G : SimpleGraph V)
    (m : StableSet G →₀ ℕ) :
    toricMap K G (monomial m (1 : K)) = monomial (mdeg m) (1 : K) := by
  induction m using Finsupp.induction with
  | zero =>
    rw [mdeg_zero]
    simp [MvPolynomial.monomial_zero']
  | single_add S k f hSf hk ih =>
    have hmul : monomial (Finsupp.single S k + f) (1 : K) =
        (X S) ^ k * monomial f (1 : K) := by
      have hpow : (X S : MvPolynomial (StableSet G) K) ^ k =
          monomial (Finsupp.single S k) (1 : K) := by
        rw [MvPolynomial.X, monomial_pow_one, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hpow, MvPolynomial.monomial_mul, one_mul]
    rw [hmul, map_mul, map_pow, toricMap_X, ih, monomial_pow_one, MvPolynomial.monomial_mul,
      one_mul, mdeg_add, mdeg_single]

private lemma monomial_sub_mem_toricIdeal {K V : Type} [Field K] [Fintype V] (G : SimpleGraph V)
    {m₁ m₂ : StableSet G →₀ ℕ} (h : mdeg m₁ = mdeg m₂) :
    monomial m₁ (1 : K) - monomial m₂ (1 : K) ∈ toricIdeal K G := by
  rw [toricIdeal, RingHom.mem_ker, map_sub,
    toricMap_monomial_one, toricMap_monomial_one, h, sub_self]

private lemma mdeg_eq_of_quad_mem_toricIdeal {K V : Type} [Field K] [Fintype V]
    (G : SimpleGraph V) {a b c d : StableSet G}
    (hmem : (X a * X b - X c * X d : MvPolynomial (StableSet G) K) ∈ toricIdeal K G) :
    mdeg (Finsupp.single a 1 + Finsupp.single b 1) =
      mdeg (Finsupp.single c 1 + Finsupp.single d 1) := by
  have hab : (X a * X b : MvPolynomial (StableSet G) K) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  have hcd : (X c * X d : MvPolynomial (StableSet G) K) =
      monomial (Finsupp.single c 1 + Finsupp.single d 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [toricIdeal, RingHom.mem_ker, hab, hcd, map_sub,
    toricMap_monomial_one, toricMap_monomial_one, sub_eq_zero] at hmem
  have hcoeff := congrArg
    (MvPolynomial.coeff (mdeg (Finsupp.single a 1 + Finsupp.single b 1))) hmem
  rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, if_pos rfl] at hcoeff
  by_contra hne
  rw [if_neg (Ne.symm hne)] at hcoeff
  exact one_ne_zero hcoeff

private lemma not_quad_gen_of_isolated {K V : Type} [Field K] [Fintype V] (G : SimpleGraph V)
    (m₁ m₂ : StableSet G →₀ ℕ) (hne : m₁ ≠ m₂) (hdeg : mdeg m₁ = mdeg m₂)
    (hiso : ∀ (r : StableSet G →₀ ℕ) (a b c d : StableSet G),
      mdeg (Finsupp.single a 1 + Finsupp.single b 1) =
        mdeg (Finsupp.single c 1 + Finsupp.single d 1) →
      (r + Finsupp.single a 1 + Finsupp.single b 1 = m₁ ↔
        r + Finsupp.single c 1 + Finsupp.single d 1 = m₁)) :
    ¬ IsGeneratedByQuadraticBinomials (toricIdeal K G) := by
  intro hgen
  set Q : Set (MvPolynomial (StableSet G) K) :=
    {f | f ∈ toricIdeal K G ∧ ∃ a b c d : StableSet G, f = X a * X b - X c * X d}
  have hzero : ∀ p ∈ Ideal.span Q, ∀ q : MvPolynomial (StableSet G) K,
      MvPolynomial.coeff m₁ (q * p) = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro g hg q
      rcases hg with ⟨hgI, a, b, c, d, rfl⟩
      have hmd := mdeg_eq_of_quad_mem_toricIdeal G hgI
      have hab : (X a * X b : MvPolynomial (StableSet G) K) =
          monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      have hcd : (X c * X d : MvPolynomial (StableSet G) K) =
          monomial (Finsupp.single c 1 + Finsupp.single d 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      rw [hab, hcd]
      induction q using MvPolynomial.induction_on' with
      | monomial r α =>
        rw [mul_sub, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one,
          MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
          ← add_assoc, ← add_assoc]
        by_cases h1 : r + Finsupp.single a 1 + Finsupp.single b 1 = m₁
        · rw [if_pos h1, if_pos ((hiso r a b c d hmd).mp h1), sub_self]
        · rw [if_neg h1, if_neg (mt (hiso r a b c d hmd).mpr h1), sub_self]
      | add p₁ p₂ ih₁ ih₂ =>
        rw [add_mul, MvPolynomial.coeff_add, ih₁, ih₂, add_zero]
    · intro q; simp
    · intro p₁ p₂ _ _ ih₁ ih₂ q
      rw [mul_add, MvPolynomial.coeff_add, ih₁, ih₂, add_zero]
    · intro c p _ ih q
      rw [smul_eq_mul, ← mul_assoc]
      exact ih (q * c)
  have hmem : monomial m₁ (1 : K) - monomial m₂ (1 : K) ∈ Ideal.span Q := by
    rw [← hgen]
    exact monomial_sub_mem_toricIdeal G hdeg
  have h1 := hzero _ hmem 1
  rw [one_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
    if_pos rfl, if_neg hne.symm, sub_zero] at h1
  exact one_ne_zero h1

/-! ### Section 2: Cycle graph helpers and `¬ HasOddHole G` -/

private lemma cycleGraph_adj_iff_val {k : ℕ} (hk : 5 ≤ k) (u v : Fin k) :
    (cycleGraph k).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = k) ∨ (v.val = 0 ∧ u.val + 1 = k) := by
  have : NeZero k := ⟨by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  have hsub : ∀ x y : Fin k, (x - y).val = 1 ↔
      y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val + 1 = k) := by
    intro x y
    have h1 : (x - y).val = 1 ↔ x - y = ⟨1, by omega⟩ :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rw [h1, sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add]
    dsimp only
    have hx := x.isLt
    have hy := y.isLt
    by_cases hy1 : 1 + y.val < k
    · rw [Nat.mod_eq_of_lt hy1]; omega
    · have hy2 : 1 + y.val = k := by omega
      rw [hy2, Nat.mod_self]; omega
  rw [hsub u v, hsub v u]
  tauto

private lemma cycleGraph_clique_card_le_two {k : ℕ} (hk : 5 ≤ k) (t : Finset (Fin k))
    (ht : (cycleGraph k).IsClique (t : Set (Fin k))) : t.card ≤ 2 := by
  by_contra hgt
  have h3 : 2 < t.card := Nat.lt_of_not_ge hgt
  rw [Finset.two_lt_card] at h3
  rcases h3 with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  have h_ab := (cycleGraph_adj_iff_val hk a b).mp (ht ha hb hab)
  have h_ac := (cycleGraph_adj_iff_val hk a c).mp (ht ha hc hac)
  have h_bc := (cycleGraph_adj_iff_val hk b c).mp (ht hb hc hbc)
  have hne_ab : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hne_ac : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have hne_bc : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  omega

private lemma colorable_of_embedding_of_perfect {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : IsPerfectGraph G)
    (e : H ↪g G) (m : ℕ) (hclique : ∀ t : Finset W, H.IsClique (t : Set W) → t.card ≤ m) :
    H.Colorable m := by
  set S : Set V := Set.range e
  let eEquiv : W ≃ S := Equiv.ofBijective (fun w => ⟨e w, w, rfl⟩)
    ⟨fun w₁ w₂ h => e.injective (Subtype.ext_iff.mp h),
     fun ⟨_, w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
  let eIso : H ≃g G.induce S :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {a b} => e.map_rel_iff }
  have hcl : (G.induce S).cliqueNum ≤ m := by
    obtain ⟨t, ht_cl, ht_card⟩ := (G.induce S).exists_isNClique_cliqueNum
    rw [← ht_card]
    let t' : Finset W := t.map eIso.symm.toEquiv.toEmbedding
    have ht'_card : t'.card = t.card := Finset.card_map _
    rw [← ht'_card]
    refine hclique t' ?_
    intro x hx y hy hxy
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe, t'] at hx hy
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    have hxy' : x' ≠ y' := fun h => hxy (congrArg eIso.symm h)
    exact eIso.symm.map_rel_iff.mpr (ht_cl hx' hy' hxy')
  have hchr : (G.induce S).chromaticNumber ≤ m := by
    rw [hG S]
    exact Nat.cast_le.mpr hcl
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hchr
  exact ⟨c.comp eIso.toHom⟩

private lemma not_hasOddHole {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : IsPerfectGraph G) : ¬ HasOddHole G := by
  rintro ⟨k, hk, hodd, ⟨e⟩⟩
  have hcol : (cycleGraph k).Colorable 2 :=
    colorable_of_embedding_of_perfect hG e 2 (cycleGraph_clique_card_le_two hk)
  have hle : (cycleGraph k).chromaticNumber ≤ 2 := hcol.chromaticNumber_le
  have heq : (cycleGraph k).chromaticNumber = 3 :=
    SimpleGraph.chromaticNumber_cycleGraph_of_odd k (by omega) hodd
  rw [heq] at hle
  norm_num at hle

/-! ### Section 3: `¬ HasAntihole G` (odd antiholes via perfection, even antiholes via toric obstruction) -/

private lemma not_odd_antihole {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : IsPerfectGraph G) {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k)
    (e : (cycleGraph k)ᶜ ↪g G) : False := by
  rcases hodd with ⟨m, rfl⟩
  have hclique : ∀ t : Finset (Fin (2 * m + 1)),
      (cycleGraph (2 * m + 1))ᶜ.IsClique (t : Set (Fin (2 * m + 1))) → t.card ≤ m := by
    intro t ht
    let f : Fin (2 * m + 1) → Fin (2 * m + 1) :=
      fun x => ⟨(x.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hval : (x.val + 1) % (2 * m + 1) = (y.val + 1) % (2 * m + 1) :=
        congrArg Fin.val hxy
      apply Fin.ext
      have hx := x.isLt
      have hy := y.isLt
      by_cases hx1 : x.val + 1 < 2 * m + 1 <;> by_cases hy1 : y.val + 1 < 2 * m + 1
      · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hval; omega
      · rw [Nat.mod_eq_of_lt hx1, show y.val + 1 = 2 * m + 1 by omega, Nat.mod_self] at hval
        omega
      · rw [Nat.mod_eq_of_lt hy1, show x.val + 1 = 2 * m + 1 by omega, Nat.mod_self] at hval
        omega
      · omega
    have hf_adj : ∀ x : Fin (2 * m + 1), (cycleGraph (2 * m + 1)).Adj x (f x) := by
      intro x
      rw [cycleGraph_adj_iff_val hk]
      have hx := x.isLt
      by_cases hx1 : x.val + 1 < 2 * m + 1
      · left; simp [f, Nat.mod_eq_of_lt hx1]
      · right; right; right
        have hx2 : x.val + 1 = 2 * m + 1 := by omega
        simp [f, hx2]
    have hdisj : Disjoint t (t.image f) := by
      rw [Finset.disjoint_left]
      intro y hy hyf
      rw [Finset.mem_image] at hyf
      rcases hyf with ⟨x, hx, rfl⟩
      have hne : x ≠ f x := (cycleGraph (2 * m + 1)).ne_of_adj (hf_adj x)
      have hadj_c := ht hx hy hne
      exact hadj_c.2 (hf_adj x)
    have hcard : (t ∪ t.image f).card ≤ Fintype.card (Fin (2 * m + 1)) :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective t hf_inj,
      Fintype.card_fin] at hcard
    omega
  obtain ⟨c⟩ := colorable_of_embedding_of_perfect hG e m hclique
  have hsum : ∑ i : Fin m, (Finset.univ.filter fun v : Fin (2 * m + 1) => c v = i).card =
      2 * m + 1 := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ.biUnion fun i : Fin m =>
          Finset.univ.filter fun v : Fin (2 * m + 1) => c v = i) = Finset.univ := by
        ext v; simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hij (hv₁.symm.trans hv₂)
  have hle : ∑ i : Fin m, (Finset.univ.filter fun v : Fin (2 * m + 1) => c v = i).card ≤
      ∑ _i : Fin m, 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine cycleGraph_clique_card_le_two hk _ ?_
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_contra hnotadj
    have hadjc : (cycleGraph (2 * m + 1))ᶜ.Adj x y := ⟨hxy, hnotadj⟩
    exact c.valid hadjc (hx.trans hy.symm)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  omega

private lemma stableSet_range_card_le_two {V : Type} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 5 ≤ k) (e : (cycleGraph k)ᶜ ↪g G) (S : StableSet G)
    (hS : ∀ v ∈ S.1, v ∈ Set.range e) : S.1.card ≤ 2 := by
  let t : Finset (Fin k) := Finset.univ.filter fun u => e u ∈ S.1
  have hcard : S.1.card = t.card := by
    have himg : t.image e = S.1 := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, t]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hv; rcases hS v hv with ⟨u, rfl⟩; exact ⟨u, hv, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ e.injective]
  rw [hcard]
  refine cycleGraph_clique_card_le_two hk t ?_
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, t] at hx hy
  have hne : e x ≠ e y := fun h => hxy (e.injective h)
  have hnotadj : ¬ G.Adj (e x) (e y) := S.2 hx hy hne
  rw [e.map_rel_iff] at hnotadj
  by_contra hnc
  exact hnotadj ⟨hxy, hnc⟩

private lemma not_even_antihole {K V : Type} [Field K] [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : 3 ≤ m) (e : (cycleGraph (2 * m))ᶜ ↪g G) :
    ¬ IsGeneratedByQuadraticBinomials (toricIdeal K G) := by
  have hk : 5 ≤ 2 * m := by omega
  let ev : Fin m → Fin (2 * m) := fun r => ⟨2 * r.val, by omega⟩
  let od : Fin m → Fin (2 * m) := fun r => ⟨2 * r.val + 1, by omega⟩
  let evNext : Fin m → Fin (2 * m) := fun r => ⟨(2 * r.val + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let A : Fin m → StableSet G := fun r =>
    ⟨{e (ev r), e (od r)}, by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      have hadj : (cycleGraph (2 * m)).Adj (ev r) (od r) := by
        rw [cycleGraph_adj_iff_val hk]; left; simp [ev, od]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · rw [e.map_rel_iff]; exact fun h => h.2 hadj
      · rw [e.map_rel_iff]; exact fun h => h.2 hadj.symm
      · exact (hxy rfl).elim⟩
  let B : Fin m → StableSet G := fun r =>
    ⟨{e (od r), e (evNext r)}, by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      have hadj : (cycleGraph (2 * m)).Adj (od r) (evNext r) := by
        rw [cycleGraph_adj_iff_val hk]
        by_cases hr : 2 * r.val + 2 < 2 * m
        · left; simp [od, evNext, Nat.mod_eq_of_lt hr]
        · right; right; right
          have hr2 : 2 * r.val + 2 = 2 * m := by omega
          simp [od, evNext, hr2]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · rw [e.map_rel_iff]; exact fun h => h.2 hadj
      · rw [e.map_rel_iff]; exact fun h => h.2 hadj.symm
      · exact (hxy rfl).elim⟩
  let m₁ : StableSet G →₀ ℕ := ∑ r : Fin m, Finsupp.single (A r) 1
  let m₂ : StableSet G →₀ ℕ := ∑ r : Fin m, Finsupp.single (B r) 1
  have hA_inj : Function.Injective A := by
    intro i j hij
    have hmem : e (ev i) ∈ (A j).1 := by
      rw [← hij]; simp [A]
    simp only [Finset.mem_insert, Finset.mem_singleton, A] at hmem
    rcases hmem with h | h
    · have hv := congrArg Fin.val (e.injective h)
      simp only [ev] at hv; exact Fin.ext (by omega)
    · have hv := congrArg Fin.val (e.injective h)
      simp only [ev, od] at hv; omega
  have hm₁_apply : ∀ S : StableSet G, m₁ S = if ∃ r : Fin m, A r = S then 1 else 0 := by
    intro S
    simp only [m₁, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases h : ∃ r : Fin m, A r = S
    · rcases h with ⟨r, rfl⟩
      rw [if_pos ⟨r, rfl⟩, Finset.sum_eq_single r]
      · simp
      · intro i _ hir; rw [if_neg (fun hi => hir (hA_inj hi))]
      · intro h; exact absurd (Finset.mem_univ r) h
    · rw [if_neg h, Finset.sum_eq_zero]
      intro i _; rw [if_neg (fun hi => h ⟨i, hi⟩)]
  have hne : m₁ ≠ m₂ := by
    intro heq
    have h0 : m₁ (A ⟨0, by omega⟩) = m₂ (A ⟨0, by omega⟩) := congrArg (· (A ⟨0, by omega⟩)) heq
    rw [hm₁_apply, if_pos ⟨⟨0, by omega⟩, rfl⟩] at h0
    have hB0 : m₂ (A ⟨0, by omega⟩) = 0 := by
      simp only [m₂, Finsupp.finsetSum_apply, Finsupp.single_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      intro hBA
      have h1 : e (ev ⟨0, by omega⟩) ∈ (B r).1 := by rw [hBA]; simp [A]
      have h2 : e (od ⟨0, by omega⟩) ∈ (B r).1 := by rw [hBA]; simp [A]
      simp only [Finset.mem_insert, Finset.mem_singleton, B] at h1 h2
      rcases h1 with h1 | h1
      · have hv := congrArg Fin.val (e.injective h1); simp [ev, od] at hv
      · have hv1 := congrArg Fin.val (e.injective h1)
        simp only [ev, evNext, mul_zero] at hv1
        have hr : r.val = m - 1 := by
          by_cases hlt : 2 * r.val + 2 < 2 * m
          · rw [Nat.mod_eq_of_lt hlt] at hv1; omega
          · omega
        rcases h2 with h2 | h2
        · have hv2 := congrArg Fin.val (e.injective h2); simp [od] at hv2; omega
        · have hv2 := congrArg Fin.val (e.injective h2)
          simp only [od, evNext, mul_zero, zero_add] at hv2
          have : 2 * r.val + 2 = 2 * m := by omega
          rw [this, Nat.mod_self] at hv2; omega
    omega
  have hdeg : mdeg m₁ = mdeg m₂ := by
    ext x
    cases x with
    | none =>
      simp only [m₁, m₂, mdeg_finset_sum, mdeg_single, one_nsmul, Finsupp.finsetSum_apply,
        setDeg_none]
    | some v =>
      simp only [m₁, m₂, mdeg_finset_sum, mdeg_single, one_nsmul, Finsupp.finsetSum_apply,
        setDeg_some]
      by_cases hv : v ∈ Set.range e
      · rcases hv with ⟨u, rfl⟩
        have hLHS : ∑ r : Fin m, (if e u ∈ (A r).1 then 1 else 0) = 1 := by
          let r0 : Fin m := ⟨u.val / 2, by omega⟩
          rw [Finset.sum_eq_single r0]
          · rw [if_pos]; simp only [A, Finset.mem_insert, Finset.mem_singleton, ev, od, r0]
            by_cases hu : u.val % 2 = 0
            · left; congr 1; apply Fin.ext; simp; omega
            · right; congr 1; apply Fin.ext; simp; omega
          · intro r _ hrr0
            rw [if_neg]; intro hmem
            simp only [A, Finset.mem_insert, Finset.mem_singleton] at hmem
            apply hrr0; apply Fin.ext
            rcases hmem with h | h
            · have hv := congrArg Fin.val (e.injective h); simp only [ev] at hv; simp only [r0]; omega
            · have hv := congrArg Fin.val (e.injective h); simp only [od] at hv; simp only [r0]; omega
          · intro h; exact absurd (Finset.mem_univ r0) h
        have hRHS : ∑ r : Fin m, (if e u ∈ (B r).1 then 1 else 0) = 1 := by
          let r0 : Fin m := if u.val = 0 then ⟨m - 1, by omega⟩ else ⟨(u.val - 1) / 2, by omega⟩
          rw [Finset.sum_eq_single r0]
          · rw [if_pos]; simp only [B, Finset.mem_insert, Finset.mem_singleton, od, evNext]
            by_cases hu0 : u.val = 0
            · right; congr 1; apply Fin.ext
              simp only [r0, if_pos hu0, hu0]
              have : 2 * (m - 1) + 2 = 2 * m := by omega
              rw [this, Nat.mod_self]
            · simp only [r0, if_neg hu0]
              by_cases hodd : u.val % 2 = 1
              · left; congr 1; apply Fin.ext; simp; omega
              · right; congr 1; apply Fin.ext; simp
                have hlt : 2 * ((u.val - 1) / 2) + 2 < 2 * m := by omega
                rw [Nat.mod_eq_of_lt hlt]; omega
          · intro r _ hrr0
            rw [if_neg]; intro hmem
            simp only [B, Finset.mem_insert, Finset.mem_singleton] at hmem
            apply hrr0; apply Fin.ext
            rcases hmem with h | h
            · have hv := congrArg Fin.val (e.injective h); simp only [od] at hv
              have hu0 : u.val ≠ 0 := by omega
              simp only [r0, if_neg hu0]; omega
            · have hv := congrArg Fin.val (e.injective h); simp only [evNext] at hv
              by_cases hr : 2 * r.val + 2 < 2 * m
              · rw [Nat.mod_eq_of_lt hr] at hv
                have hu0 : u.val ≠ 0 := by omega
                simp only [r0, if_neg hu0]; omega
              · have hr2 : 2 * r.val + 2 = 2 * m := by omega
                rw [hr2, Nat.mod_self] at hv
                simp only [r0, if_pos hv]; omega
          · intro h; exact absurd (Finset.mem_univ r0) h
        rw [hLHS, hRHS]
      · have hLHS : ∑ r : Fin m, (if v ∈ (A r).1 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [if_neg]; intro hmem
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hv ⟨ev r, rfl⟩
          · exact hv ⟨od r, rfl⟩
        have hRHS : ∑ r : Fin m, (if v ∈ (B r).1 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [if_neg]; intro hmem
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hv ⟨od r, rfl⟩
          · exact hv ⟨evNext r, rfl⟩
        rw [hLHS, hRHS]
  have honeway : ∀ (r : StableSet G →₀ ℕ) (a b c d : StableSet G),
      mdeg (Finsupp.single a 1 + Finsupp.single b 1) =
        mdeg (Finsupp.single c 1 + Finsupp.single d 1) →
      r + Finsupp.single a 1 + Finsupp.single b 1 = m₁ →
      Finsupp.single c 1 + Finsupp.single d 1 = Finsupp.single a 1 + Finsupp.single b 1 := by
    intro r a b c d hmd hrab
    have ha_le : 1 ≤ m₁ a := by
      have := congrArg (· a) hrab
      simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at this
      omega
    have hb_le : 1 ≤ m₁ b := by
      have := congrArg (· b) hrab
      simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at this
      omega
    have hab_ne : a ≠ b := by
      rintro rfl
      have h2 := congrArg (· a) hrab
      simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at h2
      have hle1 : m₁ a ≤ 1 := by rw [hm₁_apply]; split_ifs <;> omega
      omega
    rw [hm₁_apply] at ha_le hb_le
    have ha_ex : ∃ i : Fin m, A i = a := by by_contra h; rw [if_neg h] at ha_le; omega
    have hb_ex : ∃ j : Fin m, A j = b := by by_contra h; rw [if_neg h] at hb_le; omega
    rcases ha_ex with ⟨i, rfl⟩
    rcases hb_ex with ⟨j, rfl⟩
    have hij : i ≠ j := fun h => hab_ne (congrArg A h)
    have hdisj_ab : Disjoint (A i).1 (A j).1 := by
      rw [Finset.disjoint_left]
      intro v hvi hvj
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hvi hvj
      rcases hvi with rfl | rfl <;> rcases hvj with h | h <;>
        (have hv := congrArg Fin.val (e.injective h); simp only [ev, od] at hv)
      · exact hij (Fin.ext (by omega))
      · omega
      · omega
      · exact hij (Fin.ext (by omega))
    have hcount : ∀ v : V,
        (if v ∈ c.1 then 1 else 0) + (if v ∈ d.1 then 1 else 0) =
          (if v ∈ (A i).1 then 1 else 0) + (if v ∈ (A j).1 then 1 else 0) := by
      intro v
      have hv := congrArg (fun f => f (some v)) hmd.symm
      simp only [mdeg_add, mdeg_single, one_nsmul, Finsupp.add_apply, setDeg_some] at hv
      exact hv
    have hc_sub : c.1 ⊆ (A i).1 ∪ (A j).1 := by
      intro v hvc
      have hv := hcount v
      rw [if_pos hvc] at hv
      by_contra hnot
      rw [Finset.mem_union] at hnot
      push Not at hnot
      rw [if_neg hnot.1, if_neg hnot.2] at hv
      omega
    have hd_sub : d.1 ⊆ (A i).1 ∪ (A j).1 := by
      intro v hvd
      have hv := hcount v
      rw [if_pos hvd] at hv
      by_contra hnot
      rw [Finset.mem_union] at hnot
      push Not at hnot
      rw [if_neg hnot.1, if_neg hnot.2] at hv
      omega
    have hcd_disj : Disjoint c.1 d.1 := by
      rw [Finset.disjoint_left]
      intro v hvc hvd
      have hv := hcount v
      rw [if_pos hvc, if_pos hvd] at hv
      have : ¬ (v ∈ (A i).1 ∧ v ∈ (A j).1) := fun ⟨h1, h2⟩ =>
        Finset.disjoint_left.mp hdisj_ab h1 h2
      by_cases h1 : v ∈ (A i).1 <;> by_cases h2 : v ∈ (A j).1
      · exact this ⟨h1, h2⟩
      · rw [if_pos h1, if_neg h2] at hv; omega
      · rw [if_neg h1, if_pos h2] at hv; omega
      · rw [if_neg h1, if_neg h2] at hv; omega
    have hcd_union : c.1 ∪ d.1 = (A i).1 ∪ (A j).1 := by
      ext v
      constructor
      · intro hv; rw [Finset.mem_union] at hv
        rcases hv with h | h; exact hc_sub h; exact hd_sub h
      · intro hv; rw [Finset.mem_union] at hv ⊢
        have hc := hcount v
        by_contra hnot; push Not at hnot
        rw [if_neg hnot.1, if_neg hnot.2] at hc
        rcases hv with h | h
        · rw [if_pos h] at hc; omega
        · rw [if_pos h] at hc; omega
    have hAi_card : (A i).1.card = 2 := by
      refine Finset.card_pair fun h => ?_
      have hv := congrArg Fin.val (e.injective h); simp [ev, od] at hv
    have hAj_card : (A j).1.card = 2 := by
      refine Finset.card_pair fun h => ?_
      have hv := congrArg Fin.val (e.injective h); simp [ev, od] at hv
    have hsum_card : c.1.card + d.1.card = 4 := by
      rw [← Finset.card_union_of_disjoint hcd_disj, hcd_union,
        Finset.card_union_of_disjoint hdisj_ab, hAi_card, hAj_card]
    have hrange_sub : ∀ v ∈ (A i).1 ∪ (A j).1, v ∈ Set.range e := by
      intro v hv
      simp only [Finset.mem_union, A, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with (rfl | rfl) | (rfl | rfl)
      · exact ⟨ev i, rfl⟩
      · exact ⟨od i, rfl⟩
      · exact ⟨ev j, rfl⟩
      · exact ⟨od j, rfl⟩
    have hc_le : c.1.card ≤ 2 :=
      stableSet_range_card_le_two hk e c (fun v hv => hrange_sub v (hc_sub hv))
    have hd_le : d.1.card ≤ 2 :=
      stableSet_range_card_le_two hk e d (fun v hv => hrange_sub v (hd_sub hv))
    have hc_card : c.1.card = 2 := by omega
    have hd_card : d.1.card = 2 := by omega
    -- Helper: if a StableSet `X` of card 2 is paired with `Y` of card 2 partitioning `A i ∪ A j`,
    -- and `e (ev i) ∈ X.1`, then `X = A i` and `Y = A j`.
    have hpair : ∀ (X Y : StableSet G),
        X.1.card = 2 → Y.1.card = 2 → Disjoint X.1 Y.1 →
        X.1 ∪ Y.1 = (A i).1 ∪ (A j).1 → e (ev i) ∈ X.1 → X = A i ∧ Y = A j := by
      intro X Y hXc hYc hXYd hXYu hmemX
      have hXsub : X.1 ⊆ (A i).1 ∪ (A j).1 := hXYu ▸ Finset.subset_union_left
      have hYsub : Y.1 ⊆ (A i).1 ∪ (A j).1 := hXYu ▸ Finset.subset_union_right
      have hAdj : ∀ (u w : Fin (2 * m)), u ≠ w → ∀ S : StableSet G,
          e u ∈ S.1 → e w ∈ S.1 → (cycleGraph (2 * m)).Adj u w := by
        intro u w huw S hu hw
        have hna : ¬ G.Adj (e u) (e w) := S.2 hu hw (fun h => huw (e.injective h))
        rw [e.map_rel_iff] at hna
        by_contra hnc; exact hna ⟨huw, hnc⟩
      have hnot_evj : e (ev j) ∉ X.1 := by
        intro hjX
        have hne : ev i ≠ ev j := fun h => hij (Fin.ext (by
          have := congrArg Fin.val h; simp [ev] at this; omega))
        have hadj := (cycleGraph_adj_iff_val hk (ev i) (ev j)).mp (hAdj (ev i) (ev j) hne X hmemX hjX)
        simp only [ev] at hadj; omega
      have hnot_odj : e (od j) ∉ X.1 := by
        intro hojX
        have hne : ev i ≠ od j := fun h => by
          have := congrArg Fin.val h; simp [ev, od] at this; omega
        have hadj := (cycleGraph_adj_iff_val hk (ev i) (od j)).mp (hAdj (ev i) (od j) hne X hmemX hojX)
        have hXeq : X.1 = {e (ev i), e (od j)} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl; exact hmemX; exact hojX
          · rw [hXc, Finset.card_pair (fun h => hne (e.injective h))]
        have hodi_Y : e (od i) ∈ Y.1 := by
          have hmem : e (od i) ∈ X.1 ∪ Y.1 := by rw [hXYu]; simp [A]
          rw [Finset.mem_union] at hmem
          rcases hmem with h | h
          · rw [hXeq] at h
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h
            · have hv := congrArg Fin.val (e.injective h); simp only [ev, od] at hv; omega
            · have hv := congrArg Fin.val (e.injective h); simp only [od] at hv
              exact (hij (Fin.ext (by omega))).elim
          · exact h
        have hevj_Y : e (ev j) ∈ Y.1 := by
          have hmem : e (ev j) ∈ X.1 ∪ Y.1 := by rw [hXYu]; simp [A]
          rw [Finset.mem_union] at hmem
          exact hmem.resolve_left hnot_evj
        have hne2 : od i ≠ ev j := fun h => by
          have := congrArg Fin.val h; simp [ev, od] at this; omega
        have hadj2 := (cycleGraph_adj_iff_val hk (od i) (ev j)).mp
          (hAdj (od i) (ev j) hne2 Y hodi_Y hevj_Y)
        simp only [ev, od] at hadj hadj2
        have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      have hX_eq_Ai : X.1 = (A i).1 := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [hXc, hAi_card])
        intro v hv
        have hvu := hXsub hv
        simp only [Finset.mem_union, A, Finset.mem_insert, Finset.mem_singleton] at hvu ⊢
        rcases hvu with h | (rfl | rfl)
        · exact h
        · exact (hnot_evj hv).elim
        · exact (hnot_odj hv).elim
      have hY_eq_Aj : Y.1 = (A j).1 := by
        ext v
        constructor
        · intro hvY
          have hvu := hYsub hvY
          rw [Finset.mem_union] at hvu
          exact hvu.resolve_left (fun hvAi =>
            Finset.disjoint_left.mp hXYd (hX_eq_Ai.symm ▸ hvAi) hvY)
        · intro hvAj
          have hvu : v ∈ X.1 ∪ Y.1 := by rw [hXYu, Finset.mem_union]; right; exact hvAj
          rw [Finset.mem_union] at hvu
          exact hvu.resolve_left (fun hvX =>
            Finset.disjoint_left.mp hdisj_ab (hX_eq_Ai ▸ hvX) hvAj)
      exact ⟨Subtype.ext hX_eq_Ai, Subtype.ext hY_eq_Aj⟩
    have hevi_mem : e (ev i) ∈ c.1 ∪ d.1 := by rw [hcd_union]; simp [A]
    rw [Finset.mem_union] at hevi_mem
    rcases hevi_mem with hc_mem | hd_mem
    · obtain ⟨rfl, rfl⟩ := hpair c d hc_card hd_card hcd_disj hcd_union hc_mem
      rfl
    · obtain ⟨rfl, rfl⟩ := hpair d c hd_card hc_card hcd_disj.symm
        (Finset.union_comm d.1 c.1 ▸ hcd_union) hd_mem
      exact add_comm _ _
  refine not_quad_gen_of_isolated G m₁ m₂ hne hdeg ?_
  intro r a b c d hmd
  constructor
  · intro hrab
    have hcd := honeway r a b c d hmd hrab
    rw [add_assoc, hcd, ← add_assoc, hrab]
  · intro hrcd
    have hab := honeway r c d a b hmd.symm hrcd
    rw [add_assoc, hab, ← add_assoc, hrcd]

private lemma not_hasAntihole {K V : Type} [Field K] [Fintype V] {G : SimpleGraph V}
    (hG : IsPerfectGraph G) (hquad : IsGeneratedByQuadraticBinomials (toricIdeal K G)) :
    ¬ HasAntihole G := by
  rintro ⟨k, hk, ⟨e⟩⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · have hm : 3 ≤ m := by omega
    have h2m : m + m = 2 * m := by omega
    rw [h2m] at e
    exact not_even_antihole hm e hquad
  · exact not_odd_antihole hG hk hodd e

/-! ### Section 4: `¬ HasOddStretcher G` via degree-3 fiber isolation -/

private lemma stretcherLen_ge_two {s t u : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : 1 ≤ u)
    (p : Fin 3) : 2 ≤ stretcherLen s t u p := by
  fin_cases p <;> simp [stretcherLen] <;> omega

private lemma stretcherLen_even {s t u : ℕ} (p : Fin 3) : Even (stretcherLen s t u p) := by
  fin_cases p <;> simp [stretcherLen]

private lemma oddStretcher_adj_path {s t u : ℕ} (p : Fin 3)
    (a b : Fin (stretcherLen s t u p)) (hab : a.val + 1 = b.val) :
    (oddStretcher s t u).Adj ⟨p, a⟩ ⟨p, b⟩ := by
  rw [oddStretcher, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨rfl, hab⟩)⟩
  intro h
  have h2 : a = b := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  omega

private lemma oddStretcher_adj_start {s t u : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : 1 ≤ u)
    {p q : Fin 3} (hpq : p ≠ q) :
    (oddStretcher s t u).Adj
      ⟨p, ⟨0, by have := stretcherLen_ge_two hs ht hu p; omega⟩⟩
      ⟨q, ⟨0, by have := stretcherLen_ge_two hs ht hu q; omega⟩⟩ := by
  rw [oddStretcher, SimpleGraph.fromRel_adj]
  refine ⟨fun h => hpq (Sigma.mk.inj_iff.mp h).1, Or.inl (Or.inr (Or.inl ⟨hpq, rfl, rfl⟩))⟩

private lemma oddStretcher_adj_end {s t u : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : 1 ≤ u)
    {p q : Fin 3} (hpq : p ≠ q) :
    (oddStretcher s t u).Adj
      ⟨p, ⟨stretcherLen s t u p - 1, by have := stretcherLen_ge_two hs ht hu p; omega⟩⟩
      ⟨q, ⟨stretcherLen s t u q - 1, by have := stretcherLen_ge_two hs ht hu q; omega⟩⟩ := by
  rw [oddStretcher, SimpleGraph.fromRel_adj]
  have hp := stretcherLen_ge_two hs ht hu p
  have hq := stretcherLen_ge_two hs ht hu q
  refine ⟨fun h => hpq (Sigma.mk.inj_iff.mp h).1,
    Or.inl (Or.inr (Or.inr ⟨hpq, by simp; omega, by simp; omega⟩))⟩

private def stretcherPred (s t u : ℕ) (pS pM pE : Fin 3)
    (x : Σ p : Fin 3, Fin (stretcherLen s t u p)) : Prop :=
  (x.1 = pS ∧ Even x.2.val) ∨
  (x.1 = pM ∧ Even x.2.val ∧ 0 < x.2.val) ∨
  (x.1 = pE ∧ Odd x.2.val)

private noncomputable def mkStretcherSet {V : Type} [Fintype V] {G : SimpleGraph V}
    {s t u : ℕ} (e : oddStretcher s t u ↪g G)
    (pS pM pE : Fin 3) (hSM : pS ≠ pM) (hSE : pS ≠ pE) (hME : pM ≠ pE) : StableSet G :=
  ⟨(Finset.univ.filter (fun x : Σ p : Fin 3, Fin (stretcherLen s t u p) =>
      stretcherPred s t u pS pM pE x)).image e, by
    intro v hv w hw hvw
    rw [Finset.mem_coe, Finset.mem_image] at hv hw
    rcases hv with ⟨x, hx, rfl⟩
    rcases hw with ⟨y, hy, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rw [e.map_rel_iff, oddStretcher, SimpleGraph.fromRel_adj]
    rintro ⟨_, hrel | hrel⟩
    · rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2, _⟩ | ⟨hx1, hx2⟩ <;>
        rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2, _⟩ | ⟨hy1, hy2⟩
        all_goals first
          | exact hSM (hx1.symm.trans (h1.trans hy1))
          | exact hSM (hy1.symm.trans (h1.symm.trans hx1))
          | exact hSE (hx1.symm.trans (h1.trans hy1))
          | exact hSE (hy1.symm.trans (h1.symm.trans hx1))
          | exact hME (hx1.symm.trans (h1.trans hy1))
          | exact hME (hy1.symm.trans (h1.symm.trans hx1))
          | (rcases hx2 with ⟨a, ha⟩; rcases hy2 with ⟨b, hb⟩; omega)
      · rcases hx with ⟨hx1, _⟩ | ⟨_, _, hx3⟩ | ⟨_, hx2⟩
        · rcases hy with ⟨hy1, _⟩ | ⟨_, _, hy3⟩ | ⟨_, hy2⟩
          · exact h1 (hx1.trans hy1.symm)
          · omega
          · rcases hy2 with ⟨b, hb⟩; omega
        · omega
        · rcases hx2 with ⟨a, ha⟩; omega
      · have hlenx := stretcherLen_even (s := s) (t := t) (u := u) x.1
        have hleny := stretcherLen_even (s := s) (t := t) (u := u) y.1
        rcases hlenx with ⟨lx, hlx⟩
        rcases hleny with ⟨ly, hly⟩
        rcases hx with ⟨_, hx2⟩ | ⟨_, hx2, _⟩ | ⟨hx1, _⟩
        · rcases hx2 with ⟨a, ha⟩; omega
        · rcases hx2 with ⟨a, ha⟩; omega
        · rcases hy with ⟨_, hy2⟩ | ⟨_, hy2, _⟩ | ⟨hy1, _⟩
          · rcases hy2 with ⟨b, hb⟩; omega
          · rcases hy2 with ⟨b, hb⟩; omega
          · exact h1 (hx1.trans hy1.symm)
    · rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2, _⟩ | ⟨hx1, hx2⟩ <;>
        rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2, _⟩ | ⟨hy1, hy2⟩
        all_goals first
          | exact hSM (hx1.symm.trans (h1.symm.trans hy1))
          | exact hSM (hy1.symm.trans (h1.trans hx1))
          | exact hSE (hx1.symm.trans (h1.symm.trans hy1))
          | exact hSE (hy1.symm.trans (h1.trans hx1))
          | exact hME (hx1.symm.trans (h1.symm.trans hy1))
          | exact hME (hy1.symm.trans (h1.trans hx1))
          | (rcases hx2 with ⟨a, ha⟩; rcases hy2 with ⟨b, hb⟩; omega)
      · rcases hx with ⟨hx1, _⟩ | ⟨_, _, hx3⟩ | ⟨_, hx2⟩
        · rcases hy with ⟨hy1, _⟩ | ⟨_, _, hy3⟩ | ⟨_, hy2⟩
          · exact h1 (hy1.trans hx1.symm)
          · omega
          · rcases hy2 with ⟨b, hb⟩; omega
        · omega
        · rcases hx2 with ⟨a, ha⟩; omega
      · have hlenx := stretcherLen_even (s := s) (t := t) (u := u) x.1
        have hleny := stretcherLen_even (s := s) (t := t) (u := u) y.1
        rcases hlenx with ⟨lx, hlx⟩
        rcases hleny with ⟨ly, hly⟩
        rcases hx with ⟨_, hx2⟩ | ⟨_, hx2, _⟩ | ⟨hx1, _⟩
        · rcases hx2 with ⟨a, ha⟩; omega
        · rcases hx2 with ⟨a, ha⟩; omega
        · rcases hy with ⟨_, hy2⟩ | ⟨_, hy2, _⟩ | ⟨hy1, _⟩
          · rcases hy2 with ⟨b, hb⟩; omega
          · rcases hy2 with ⟨b, hb⟩; omega
          · exact h1 (hy1.trans hx1.symm)⟩

private lemma mem_mkStretcherSet {V : Type} [Fintype V] {G : SimpleGraph V}
    {s t u : ℕ} (e : oddStretcher s t u ↪g G)
    (pS pM pE : Fin 3) (hSM : pS ≠ pM) (hSE : pS ≠ pE) (hME : pM ≠ pE)
    (x : Σ p : Fin 3, Fin (stretcherLen s t u p)) :
    e x ∈ (mkStretcherSet e pS pM pE hSM hSE hME).1 ↔ stretcherPred s t u pS pM pE x := by
  simp only [mkStretcherSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, hye⟩
    rwa [← e.injective hye]
  · intro hx; exact ⟨x, hx, rfl⟩

private lemma finsupp_sum_eq_succ {α : Type} {f : α →₀ ℕ} {n : ℕ}
    (hf : f.sum (fun _ k => k) = n + 1) :
    ∃ (a : α) (g : α →₀ ℕ), f = Finsupp.single a 1 + g ∧ g.sum (fun _ k => k) = n := by
  have hne : f ≠ 0 := by
    intro h0; rw [h0, Finsupp.sum_zero_index] at hf; omega
  obtain ⟨a, ha_mem⟩ := Finsupp.support_nonempty_iff.mpr hne
  have ha : f a ≠ 0 := Finsupp.mem_support_iff.mp ha_mem
  let g : α →₀ ℕ := f - Finsupp.single a 1
  have hfg : f = Finsupp.single a 1 + g := by
    ext x
    simp only [g, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hx : a = x
    · subst hx; simp; omega
    · simp [hx]
  have hgsum : g.sum (fun _ k => k) = n := by
    have hadd : f.sum (fun _ k => k) =
        (Finsupp.single a 1).sum (fun _ k => k) + g.sum (fun _ k => k) := by
      conv_lhs => rw [hfg]
      exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    rw [Finsupp.sum_single_index rfl] at hadd
    omega
  exact ⟨a, g, hfg, hgsum⟩

private lemma finsupp_sum_eq_zero {α : Type} {f : α →₀ ℕ}
    (hf : f.sum (fun _ k => k) = 0) : f = 0 := by
  by_contra hne
  obtain ⟨a, ha_mem⟩ := Finsupp.support_nonempty_iff.mpr hne
  have ha : f a ≠ 0 := Finsupp.mem_support_iff.mp ha_mem
  have hle : f a ≤ f.sum (fun _ k => k) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha_mem
  omega

private lemma finsupp_sum_eq_three {α : Type} {f : α →₀ ℕ}
    (hf : f.sum (fun _ k => k) = 3) :
    ∃ S : Fin 3 → α, f = ∑ i : Fin 3, Finsupp.single (S i) 1 := by
  obtain ⟨a, g₁, rfl, hg₁⟩ := finsupp_sum_eq_succ hf
  obtain ⟨b, g₂, rfl, hg₂⟩ := finsupp_sum_eq_succ hg₁
  obtain ⟨c, g₃, rfl, hg₃⟩ := finsupp_sum_eq_succ hg₂
  have h0 : g₃ = 0 := finsupp_sum_eq_zero hg₃
  subst h0
  refine ⟨![a, b, c], ?_⟩
  simp [Fin.sum_univ_three, add_assoc]

private lemma fin3_sum_eq_one_unique (P : Fin 3 → Prop) [DecidablePred P]
    (h : ∑ i : Fin 3, (if P i then 1 else 0) = 1) {a b : Fin 3} (ha : P a) (hb : P b) :
    a = b := by
  rw [Fin.sum_univ_three] at h
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | (simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at ha hb;
       rw [if_pos ha, if_pos hb] at h; split_ifs at h <;> omega)

private lemma fin3_sum_eq_one_of_not_other (P : Fin 3 → Prop) [DecidablePred P]
    (h : ∑ i : Fin 3, (if P i then 1 else 0) = 1) (a : Fin 3) (hnot : ∀ r, r ≠ a → ¬ P r) :
    P a := by
  rw [Fin.sum_univ_three] at h
  by_contra ha
  fin_cases a
  · simp only [Fin.mk_zero] at ha
    rw [if_neg ha, if_neg (hnot 1 (by decide)), if_neg (hnot 2 (by decide))] at h; omega
  · simp only [Fin.mk_one] at ha
    rw [if_neg (hnot 0 (by decide)), if_neg ha, if_neg (hnot 2 (by decide))] at h; omega
  · simp only [Fin.reduceFinMk] at ha
    rw [if_neg (hnot 0 (by decide)), if_neg (hnot 1 (by decide)), if_neg ha] at h; omega

private lemma fin3_sum_eq_two_of_not (P : Fin 3 → Prop) [DecidablePred P]
    (h : ∑ i : Fin 3, (if P i then 1 else 0) = 2) (a : Fin 3) (hnot : ¬ P a)
    {r : Fin 3} (hr : r ≠ a) : P r := by
  rw [Fin.sum_univ_three] at h
  by_contra hnr
  fin_cases a <;> fin_cases r
  all_goals first
    | exact (hr rfl).elim
    | (simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hnot hnr;
       rw [if_neg hnot, if_neg hnr] at h; split_ifs at h <;> omega)

private lemma fin3_eq_of_ne_third :
    ∀ r pM pE p : Fin 3, r ≠ pM → r ≠ pE → pM ≠ pE → p ≠ pE → p = r ∨ p = pM := by
  decide

private lemma fin3_derangement_vals :
    ∀ a b c : Fin 3, a ≠ 0 → b ≠ 1 → c ≠ 2 → a ≠ b → a ≠ c → b ≠ c →
      (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 0) := by
  decide

private lemma not_hasOddStretcher {K V : Type} [Field K] [Fintype V] {G : SimpleGraph V}
    (hquad : IsGeneratedByQuadraticBinomials (toricIdeal K G)) :
    ¬ HasOddStretcher G := by
  rintro ⟨s, t, u, hs, ht, hu, ⟨e⟩⟩
  let A : Fin 3 → StableSet G
    | 0 => mkStretcherSet e 0 1 2 (by decide) (by decide) (by decide)
    | 1 => mkStretcherSet e 1 2 0 (by decide) (by decide) (by decide)
    | 2 => mkStretcherSet e 2 0 1 (by decide) (by decide) (by decide)
  let B : Fin 3 → StableSet G
    | 0 => mkStretcherSet e 0 2 1 (by decide) (by decide) (by decide)
    | 1 => mkStretcherSet e 1 0 2 (by decide) (by decide) (by decide)
    | 2 => mkStretcherSet e 2 1 0 (by decide) (by decide) (by decide)
  let m₁ : StableSet G →₀ ℕ := ∑ i : Fin 3, Finsupp.single (A i) 1
  let m₂ : StableSet G →₀ ℕ := ∑ i : Fin 3, Finsupp.single (B i) 1
  let startV : Fin 3 → Σ p : Fin 3, Fin (stretcherLen s t u p) :=
    fun p => ⟨p, ⟨0, by have := stretcherLen_ge_two hs ht hu p; omega⟩⟩
  let endV : Fin 3 → Σ p : Fin 3, Fin (stretcherLen s t u p) :=
    fun p => ⟨p, ⟨stretcherLen s t u p - 1, by have := stretcherLen_ge_two hs ht hu p; omega⟩⟩
  have hAB_ne : ∀ i j : Fin 3, A i ≠ B j := by
    intro i j hij
    have hstart : e (startV i) ∈ (A i).1 := by
      fin_cases i
      · change e (startV 0) ∈ (mkStretcherSet e 0 1 2 _ _ _).1
        rw [mem_mkStretcherSet]; left; exact ⟨rfl, Even.zero⟩
      · change e (startV 1) ∈ (mkStretcherSet e 1 2 0 _ _ _).1
        rw [mem_mkStretcherSet]; left; exact ⟨rfl, Even.zero⟩
      · change e (startV 2) ∈ (mkStretcherSet e 2 0 1 _ _ _).1
        rw [mem_mkStretcherSet]; left; exact ⟨rfl, Even.zero⟩
    rw [hij] at hstart
    have hij_eq : i = j := by
      have hpred : ∀ pS pM pE : Fin 3, ∀ (hSM : pS ≠ pM) (hSE : pS ≠ pE) (hME : pM ≠ pE),
          e (startV i) ∈ (mkStretcherSet e pS pM pE hSM hSE hME).1 → i = pS := by
        intro pS pM pE hSM hSE hME hmem
        rw [mem_mkStretcherSet] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
        · exact h
        · simp [startV] at h
        · rcases h with ⟨c, hc⟩; simp [startV] at hc
      fin_cases j
      · exact hpred 0 2 1 _ _ _ hstart
      · exact hpred 1 0 2 _ _ _ hstart
      · exact hpred 2 1 0 _ _ _ hstart
    subst hij_eq
    have hlen : ∀ p : Fin 3, Odd (stretcherLen s t u p - 1) := by
      intro p
      have hge := stretcherLen_ge_two hs ht hu p
      rcases stretcherLen_even (s := s) (t := t) (u := u) p with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    have hnot_end : ∀ (p pS pM pE : Fin 3) (hSM : pS ≠ pM) (hSE : pS ≠ pE) (hME : pM ≠ pE),
        p ≠ pE → e (endV p) ∉ (mkStretcherSet e pS pM pE hSM hSE hME).1 := by
      intro p pS pM pE hSM hSE hME hne hmem
      rw [mem_mkStretcherSet] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
      · exact Nat.not_even_iff_odd.mpr (hlen p) h
      · exact Nat.not_even_iff_odd.mpr (hlen p) h
      · exact hne h
    fin_cases i
    · have hmem : e (endV 2) ∈ (A 0).1 := by
        change e (endV 2) ∈ (mkStretcherSet e 0 1 2 _ _ _).1
        rw [mem_mkStretcherSet]; right; right; exact ⟨rfl, hlen 2⟩
      rw [hij] at hmem
      exact hnot_end 2 0 2 1 _ _ _ (by decide) hmem
    · have hmem : e (endV 0) ∈ (A 1).1 := by
        change e (endV 0) ∈ (mkStretcherSet e 1 2 0 _ _ _).1
        rw [mem_mkStretcherSet]; right; right; exact ⟨rfl, hlen 0⟩
      rw [hij] at hmem
      exact hnot_end 0 1 0 2 _ _ _ (by decide) hmem
    · have hmem : e (endV 1) ∈ (A 2).1 := by
        change e (endV 1) ∈ (mkStretcherSet e 2 0 1 _ _ _).1
        rw [mem_mkStretcherSet]; right; right; exact ⟨rfl, hlen 1⟩
      rw [hij] at hmem
      exact hnot_end 1 2 1 0 _ _ _ (by decide) hmem
  have hne : m₁ ≠ m₂ := by
    intro heq
    have h1 : m₁ (A 0) = m₂ (A 0) := congrArg (· (A 0)) heq
    have hpos : 1 ≤ m₁ (A 0) := by
      simp only [m₁, Fin.sum_univ_three, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
      omega
    have hzero : m₂ (A 0) = 0 := by
      simp only [m₂, Finsupp.finsetSum_apply, Finsupp.single_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (hAB_ne 0 j).symm]
    omega
  have hmem_range_mk : ∀ (pS pM pE : Fin 3) (hSM : pS ≠ pM) (hSE : pS ≠ pE) (hME : pM ≠ pE)
      (v : V), v ∈ (mkStretcherSet e pS pM pE hSM hSE hME).1 → ∃ x, e x = v := by
    intro pS pM pE hSM hSE hME v hv
    rw [mkStretcherSet, Finset.mem_image] at hv
    rcases hv with ⟨x, _, hxe⟩
    exact ⟨x, hxe⟩
  have hmdeg_m₁_some : ∀ v : V, mdeg m₁ (some v) =
      if hv : ∃ x, e x = v then
        if Even hv.choose.2.val ∧ 0 < hv.choose.2.val then 2 else 1
      else 0 := by
    intro v
    simp only [m₁, mdeg_finset_sum, mdeg_single, one_nsmul, Finsupp.finsetSum_apply, setDeg_some]
    by_cases hv : ∃ x, e x = v
    · rw [dif_pos hv]
      set x := hv.choose
      have hx : e x = v := hv.choose_spec
      rw [← hx, Fin.sum_univ_three]
      change (if e x ∈ (mkStretcherSet e 0 1 2 _ _ _).1 then 1 else 0) +
        (if e x ∈ (mkStretcherSet e 1 2 0 _ _ _).1 then 1 else 0) +
        (if e x ∈ (mkStretcherSet e 2 0 1 _ _ _).1 then 1 else 0) = _
      simp only [mem_mkStretcherSet, stretcherPred]
      rcases x with ⟨p, a⟩
      fin_cases p
      · by_cases hev : Even a.val
        · have hno : ¬ Odd a.val := Nat.not_odd_iff_even.mpr hev
          by_cases hpos : 0 < a.val <;> simp [hev, hpos, hno]
        · have hodd : Odd a.val := Nat.not_even_iff_odd.mp hev
          simp [hev, hodd]
      · by_cases hev : Even a.val
        · have hno : ¬ Odd a.val := Nat.not_odd_iff_even.mpr hev
          by_cases hpos : 0 < a.val <;> simp [hev, hpos, hno]
        · have hodd : Odd a.val := Nat.not_even_iff_odd.mp hev
          simp [hev, hodd]
      · by_cases hev : Even a.val
        · have hno : ¬ Odd a.val := Nat.not_odd_iff_even.mpr hev
          by_cases hpos : 0 < a.val <;> simp [hev, hpos, hno]
        · have hodd : Odd a.val := Nat.not_even_iff_odd.mp hev
          simp [hev, hodd]
    · rw [dif_neg hv]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]; intro hmem
      fin_cases i
      · exact hv (hmem_range_mk 0 1 2 _ _ _ v hmem)
      · exact hv (hmem_range_mk 1 2 0 _ _ _ v hmem)
      · exact hv (hmem_range_mk 2 0 1 _ _ _ v hmem)
  have hmdeg_m₂_some : ∀ v : V, mdeg m₂ (some v) =
      if hv : ∃ x, e x = v then
        if Even hv.choose.2.val ∧ 0 < hv.choose.2.val then 2 else 1
      else 0 := by
    intro v
    simp only [m₂, mdeg_finset_sum, mdeg_single, one_nsmul, Finsupp.finsetSum_apply, setDeg_some]
    by_cases hv : ∃ x, e x = v
    · rw [dif_pos hv]
      set x := hv.choose
      have hx : e x = v := hv.choose_spec
      rw [← hx, Fin.sum_univ_three]
      change (if e x ∈ (mkStretcherSet e 0 2 1 _ _ _).1 then 1 else 0) +
        (if e x ∈ (mkStretcherSet e 1 0 2 _ _ _).1 then 1 else 0) +
        (if e x ∈ (mkStretcherSet e 2 1 0 _ _ _).1 then 1 else 0) = _
      simp only [mem_mkStretcherSet, stretcherPred]
      rcases x with ⟨p, a⟩
      fin_cases p
      · by_cases hev : Even a.val
        · have hno : ¬ Odd a.val := Nat.not_odd_iff_even.mpr hev
          by_cases hpos : 0 < a.val <;> simp [hev, hpos, hno]
        · have hodd : Odd a.val := Nat.not_even_iff_odd.mp hev
          simp [hev, hodd]
      · by_cases hev : Even a.val
        · have hno : ¬ Odd a.val := Nat.not_odd_iff_even.mpr hev
          by_cases hpos : 0 < a.val <;> simp [hev, hpos, hno]
        · have hodd : Odd a.val := Nat.not_even_iff_odd.mp hev
          simp [hev, hodd]
      · by_cases hev : Even a.val
        · have hno : ¬ Odd a.val := Nat.not_odd_iff_even.mpr hev
          by_cases hpos : 0 < a.val <;> simp [hev, hpos, hno]
        · have hodd : Odd a.val := Nat.not_even_iff_odd.mp hev
          simp [hev, hodd]
    · rw [dif_neg hv]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]; intro hmem
      fin_cases i
      · exact hv (hmem_range_mk 0 2 1 _ _ _ v hmem)
      · exact hv (hmem_range_mk 1 0 2 _ _ _ v hmem)
      · exact hv (hmem_range_mk 2 1 0 _ _ _ v hmem)
  have hdeg : mdeg m₁ = mdeg m₂ := by
    ext x
    cases x with
    | none =>
      simp only [m₁, m₂, mdeg_finset_sum, mdeg_single, one_nsmul, Finsupp.finsetSum_apply,
        setDeg_none]
    | some v => rw [hmdeg_m₁_some, hmdeg_m₂_some]
  -- Exact fiber characterization: every `m` with `mdeg m = mdeg m₁` equals `m₁` or `m₂`.
  have hfiber : ∀ m : StableSet G →₀ ℕ, mdeg m = mdeg m₁ → m = m₁ ∨ m = m₂ := by
    intro m hm
    have hm_sum : m.sum (fun _ k => k) = 3 := by
      rw [← mdeg_none, hm]
      simp [m₁, mdeg_finset_sum, mdeg_single, setDeg_none]
    obtain ⟨S, rfl⟩ := finsupp_sum_eq_three hm_sum
    have hcount_v : ∀ v : V,
        ∑ i : Fin 3, (if v ∈ (S i).1 then 1 else 0) = mdeg m₁ (some v) := by
      intro v
      have := congrArg (fun f => f (some v)) hm
      simp only [mdeg_finset_sum, mdeg_single, one_nsmul, Finsupp.finsetSum_apply,
        setDeg_some] at this
      exact this
    have hcount_e : ∀ x : Σ p : Fin 3, Fin (stretcherLen s t u p),
        ∑ i : Fin 3, (if e x ∈ (S i).1 then 1 else 0) =
          if Even x.2.val ∧ 0 < x.2.val then 2 else 1 := by
      intro x
      rw [hcount_v, hmdeg_m₁_some]
      have hex : ∃ y, e y = e x := ⟨x, rfl⟩
      rw [dif_pos hex, e.injective hex.choose_spec]
    -- Start triangle vertices each lie in a unique `S i`, giving a bijection `Fin 3 → Fin 3`.
    have hex_start : ∀ p : Fin 3, ∃ i : Fin 3, e (startV p) ∈ (S i).1 := by
      intro p
      have hc := hcount_e (startV p)
      by_contra hall
      push Not at hall
      have hzero : ∑ i : Fin 3, (if e (startV p) ∈ (S i).1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (hall i)
      rw [hzero] at hc
      split_ifs at hc <;> omega
    choose f hf using hex_start
    have hf_inj : Function.Injective f := by
      intro p q hpq
      by_contra hne_pq
      have hadj : G.Adj (e (startV p)) (e (startV q)) :=
        e.map_rel_iff.mpr (oddStretcher_adj_start hs ht hu hne_pq)
      have hmemq : e (startV q) ∈ (S (f p)).1 := hpq ▸ hf q
      have hne_v : e (startV p) ≠ e (startV q) := fun h => hne_pq (Sigma.mk.inj_iff.mp (e.injective h)).1
      exact (S (f p)).2 (hf p) hmemq hne_v hadj
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    let T : Fin 3 → StableSet G := fun p => S (f p)
    have hsum_eq : ∑ i : Fin 3, Finsupp.single (S i) 1 = ∑ p : Fin 3, Finsupp.single (T p) 1 := by
      exact (Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)).symm
    rw [hsum_eq]
    have hTcount_v : ∀ v : V,
        ∑ r : Fin 3, (if v ∈ (T r).1 then 1 else 0) = mdeg m₁ (some v) := by
      intro v
      rw [← hcount_v]
      exact Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)
    have hTcount_e : ∀ x : Σ p : Fin 3, Fin (stretcherLen s t u p),
        ∑ r : Fin 3, (if e x ∈ (T r).1 then 1 else 0) =
          if Even x.2.val ∧ 0 < x.2.val then 2 else 1 := by
      intro x
      rw [← hcount_e]
      exact Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)
    have hT_sub : ∀ (r : Fin 3) (v : V), v ∈ (T r).1 → ∃ x, e x = v := by
      intro r v hv
      have hc := hTcount_v v
      rw [hmdeg_m₁_some] at hc
      by_contra hnot
      rw [dif_neg hnot] at hc
      have hge : 1 ≤ ∑ i : Fin 3, (if v ∈ (T i).1 then 1 else 0) := by
        have hle := Finset.single_le_sum (f := fun i : Fin 3 => if v ∈ (T i).1 then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        rw [if_pos hv] at hle; exact hle
      omega
    have hT_start : ∀ p : Fin 3, e (startV p) ∈ (T p).1 := hf
    have hT_start_iff : ∀ (p r : Fin 3), e (startV p) ∈ (T r).1 ↔ r = p := by
      intro p r
      constructor
      · intro hmem
        have hc := hTcount_e (startV p)
        have hnotpos : ¬ (Even (startV p).2.val ∧ 0 < (startV p).2.val) := by
          simp [startV]
        rw [if_neg hnotpos] at hc
        exact fin3_sum_eq_one_unique (fun i => e (startV p) ∈ (T i).1) hc hmem (hT_start p)
      · rintro rfl; exact hT_start r
    -- For each path `p`, pick the unique `q p ≠ p` containing `e ⟨p, 1⟩`.
    have hex_one : ∀ p : Fin 3, ∃ q : Fin 3,
        e ⟨p, ⟨1, by have := stretcherLen_ge_two hs ht hu p; omega⟩⟩ ∈ (T q).1 := by
      intro p
      have hc := hTcount_e ⟨p, ⟨1, by have := stretcherLen_ge_two hs ht hu p; omega⟩⟩
      by_contra hall
      push Not at hall
      have hzero : ∑ r : Fin 3,
          (if e ⟨p, ⟨1, by have := stretcherLen_ge_two hs ht hu p; omega⟩⟩ ∈ (T r).1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => if_neg (hall r)
      rw [hzero] at hc
      split_ifs at hc <;> omega
    choose q hq using hex_one
    have hq_ne : ∀ p : Fin 3, q p ≠ p := by
      intro p hpq
      have hT_eq : T (q p) = T p := congrArg T hpq
      have hmem1 : e ⟨p, ⟨1, by have := stretcherLen_ge_two hs ht hu p; omega⟩⟩ ∈ (T p).1 := by
        rw [← hT_eq]; exact hq p
      have hadj : G.Adj (e (startV p))
          (e ⟨p, ⟨1, by have := stretcherLen_ge_two hs ht hu p; omega⟩⟩) :=
        e.map_rel_iff.mpr (oddStretcher_adj_path p _ _ rfl)
      have hne_v : e (startV p) ≠ e ⟨p, ⟨1, by have := stretcherLen_ge_two hs ht hu p; omega⟩⟩ := by
        intro h
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2
        have := congrArg Fin.val h2; simp at this
      exact (T p).2 (hT_start p) hmem1 hne_v hadj
    -- Path induction: propagate membership along each path `p`.
    have hpath : ∀ (p : Fin 3) (a : ℕ) (ha : a < stretcherLen s t u p),
        (Odd a → ∀ r : Fin 3, e ⟨p, ⟨a, ha⟩⟩ ∈ (T r).1 ↔ r = q p) ∧
        (Even a → 0 < a → ∀ r : Fin 3, e ⟨p, ⟨a, ha⟩⟩ ∈ (T r).1 ↔ r ≠ q p) := by
      intro p a
      induction a with
      | zero =>
        intro ha
        exact ⟨fun h => absurd h (by decide), fun _ h => absurd h (by omega)⟩
      | succ k ih =>
        intro ha
        by_cases hk0 : k = 0
        · subst hk0
          refine ⟨fun _ r => ?_, fun h _ => absurd h (by decide)⟩
          constructor
          · intro hmem
            have hc := hTcount_e ⟨p, ⟨1, ha⟩⟩
            have hnev : ¬ (Even (1 : ℕ) ∧ 0 < (1 : ℕ)) := by decide
            rw [if_neg hnev] at hc
            exact fin3_sum_eq_one_unique (fun i => e ⟨p, ⟨1, ha⟩⟩ ∈ (T i).1) hc hmem (hq p)
          · rintro rfl; exact hq p
        · have hklt : k < stretcherLen s t u p := by omega
          have ihk := ih hklt
          have hadj : G.Adj (e ⟨p, ⟨k, hklt⟩⟩) (e ⟨p, ⟨k + 1, ha⟩⟩) :=
            e.map_rel_iff.mpr (oddStretcher_adj_path p _ _ rfl)
          have hne_v : e ⟨p, ⟨k, hklt⟩⟩ ≠ e ⟨p, ⟨k + 1, ha⟩⟩ := by
            intro h
            have h2 := eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2
            have := congrArg Fin.val h2; simp at this
          constructor
          · intro hodd_s
            have hev_k : Even k := by rcases hodd_s with ⟨c, hc⟩; exact ⟨c, by omega⟩
            have hpos_k : 0 < k := by omega
            have hprev := ihk.2 hev_k hpos_k
            have hnot_other : ∀ r : Fin 3, r ≠ q p → e ⟨p, ⟨k + 1, ha⟩⟩ ∉ (T r).1 := by
              intro r hrq hmem
              exact (T r).2 ((hprev r).mpr hrq) hmem hne_v hadj
            have hmem_q : e ⟨p, ⟨k + 1, ha⟩⟩ ∈ (T (q p)).1 := by
              have hc := hTcount_e ⟨p, ⟨k + 1, ha⟩⟩
              have hnev : ¬ (Even (k + 1) ∧ 0 < k + 1) :=
                fun h => Nat.not_even_iff_odd.mpr hodd_s h.1
              rw [if_neg hnev] at hc
              exact fin3_sum_eq_one_of_not_other (fun i => e ⟨p, ⟨k + 1, ha⟩⟩ ∈ (T i).1)
                hc (q p) hnot_other
            intro r
            constructor
            · intro hmem; by_contra hrq; exact hnot_other r hrq hmem
            · rintro rfl; exact hmem_q
          · intro hev_s hpos_s
            have hodd_k : Odd k := by rcases hev_s with ⟨c, hc⟩; exact ⟨c - 1, by omega⟩
            have hprev := ihk.1 hodd_k
            have hnot_q : e ⟨p, ⟨k + 1, ha⟩⟩ ∉ (T (q p)).1 := by
              intro hmem
              exact (T (q p)).2 ((hprev (q p)).mpr rfl) hmem hne_v hadj
            have hmem_other : ∀ r : Fin 3, r ≠ q p → e ⟨p, ⟨k + 1, ha⟩⟩ ∈ (T r).1 := by
              have hc := hTcount_e ⟨p, ⟨k + 1, ha⟩⟩
              rw [if_pos ⟨hev_s, hpos_s⟩] at hc
              intro r hrq
              exact fin3_sum_eq_two_of_not (fun i => e ⟨p, ⟨k + 1, ha⟩⟩ ∈ (T i).1)
                hc (q p) hnot_q hrq
            intro r
            constructor
            · intro hmem hrq; exact hnot_q (hrq ▸ hmem)
            · exact hmem_other r
    -- End triangle forces `q : Fin 3 → Fin 3` to be injective!
    have hlen_odd : ∀ p : Fin 3, Odd (stretcherLen s t u p - 1) := by
      intro p
      have hge := stretcherLen_ge_two hs ht hu p
      rcases stretcherLen_even (s := s) (t := t) (u := u) p with ⟨c, hc⟩
      exact ⟨c - 1, by omega⟩
    have hT_end : ∀ p : Fin 3, e (endV p) ∈ (T (q p)).1 := by
      intro p
      have hge := stretcherLen_ge_two hs ht hu p
      exact ((hpath p (stretcherLen s t u p - 1) (by omega)).1 (hlen_odd p) (q p)).mpr rfl
    have hq_inj : Function.Injective q := by
      intro p₁ p₂ hpq
      by_contra hne_p
      have hadj : G.Adj (e (endV p₁)) (e (endV p₂)) :=
        e.map_rel_iff.mpr (oddStretcher_adj_end hs ht hu hne_p)
      have hmem2 : e (endV p₂) ∈ (T (q p₁)).1 := hpq ▸ hT_end p₂
      have hne_v : e (endV p₁) ≠ e (endV p₂) := fun h =>
        hne_p (Sigma.mk.inj_iff.mp (e.injective h)).1
      exact (T (q p₁)).2 (hT_end p₁) hmem2 hne_v hadj
    -- Helper: recover `T r = mkStretcherSet ...` from exact values of `q`.
    have hT_eq_mk : ∀ (r pM pE : Fin 3) (hSM : r ≠ pM) (hSE : r ≠ pE) (hME : pM ≠ pE),
        q r ≠ r → q pM ≠ r → q pE = r →
        T r = mkStretcherSet e r pM pE hSM hSE hME := by
      intro r pM pE hSM hSE hME hqr hqpM hqpE
      apply Subtype.ext
      ext v
      constructor
      · intro hv
        obtain ⟨x, rfl⟩ := hT_sub r v hv
        rw [mem_mkStretcherSet]
        rcases x with ⟨p, a⟩
        by_cases ha0 : a.val = 0
        · have hxa : (⟨p, a⟩ : Σ p : Fin 3, Fin (stretcherLen s t u p)) = startV p :=
            Sigma.ext rfl (heq_of_eq (Fin.ext ha0))
          rw [hxa, hT_start_iff] at hv
          left; exact ⟨hv.symm, ha0 ▸ Even.zero⟩
        · have hpos : 0 < a.val := by omega
          rcases Nat.even_or_odd a.val with hev | hodd
          · have hrq : r ≠ q p := ((hpath p a.val a.isLt).2 hev hpos r).mp hv
            have hp_ne_E : p ≠ pE := fun h => hrq (h ▸ hqpE.symm)
            have hp_cases : p = r ∨ p = pM :=
              fin3_eq_of_ne_third r pM pE p hSM hSE hME hp_ne_E
            rcases hp_cases with rfl | rfl
            · left; exact ⟨rfl, hev⟩
            · right; left; exact ⟨rfl, hev, hpos⟩
          · have hrq : r = q p := ((hpath p a.val a.isLt).1 hodd r).mp hv
            have hpE_eq : p = pE := hq_inj (hrq.symm.trans hqpE.symm)
            right; right; exact ⟨hpE_eq, hodd⟩
      · intro hv
        have hex : ∃ x, e x = v := by
          simp only [mkStretcherSet, Finset.mem_image] at hv
          rcases hv with ⟨x, _, hxe⟩; exact ⟨x, hxe⟩
        rcases hex with ⟨x, rfl⟩
        rw [mem_mkStretcherSet] at hv
        rcases x with ⟨p, a⟩
        rcases hv with ⟨rfl, hev⟩ | ⟨rfl, hev, hpos⟩ | ⟨rfl, hodd⟩
        · by_cases ha0 : a.val = 0
          · have hxa : (⟨p, a⟩ : Σ p : Fin 3, Fin (stretcherLen s t u p)) = startV p :=
              Sigma.ext rfl (heq_of_eq (Fin.ext ha0))
            rw [hxa]; exact hT_start p
          · exact ((hpath p a.val a.isLt).2 hev (by omega) p).mpr (Ne.symm hqr)
        · exact ((hpath p a.val a.isLt).2 hev hpos r).mpr (Ne.symm hqpM)
        · exact ((hpath p a.val a.isLt).1 hodd r).mpr hqpE.symm
    -- Only 2 derangements on `Fin 3`!
    have hq0_ne := hq_ne 0
    have hq1_ne := hq_ne 1
    have hq2_ne := hq_ne 2
    have hq01 : q 0 ≠ q 1 := fun h => by exact absurd (hq_inj h) (by decide)
    have hq02 : q 0 ≠ q 2 := fun h => by exact absurd (hq_inj h) (by decide)
    have hq12 : q 1 ≠ q 2 := fun h => by exact absurd (hq_inj h) (by decide)
    have hq_cases : (q 0 = 2 ∧ q 1 = 0 ∧ q 2 = 1) ∨ (q 0 = 1 ∧ q 1 = 2 ∧ q 2 = 0) :=
      fin3_derangement_vals (q 0) (q 1) (q 2) hq0_ne hq1_ne hq2_ne hq01 hq02 hq12
    rcases hq_cases with ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩
    · right
      have hT0 : T 0 = B 0 := hT_eq_mk 0 2 1 (by decide) (by decide) (by decide)
        (by rw [hq0]; decide) (by rw [hq2]; decide) hq1
      have hT1 : T 1 = B 1 := hT_eq_mk 1 0 2 (by decide) (by decide) (by decide)
        (by rw [hq1]; decide) (by rw [hq0]; decide) hq2
      have hT2 : T 2 = B 2 := hT_eq_mk 2 1 0 (by decide) (by decide) (by decide)
        (by rw [hq2]; decide) (by rw [hq1]; decide) hq0
      simp only [m₂, Fin.sum_univ_three, hT0, hT1, hT2]
    · left
      have hT0 : T 0 = A 0 := hT_eq_mk 0 1 2 (by decide) (by decide) (by decide)
        (by rw [hq0]; decide) (by rw [hq1]; decide) hq2
      have hT1 : T 1 = A 1 := hT_eq_mk 1 2 0 (by decide) (by decide) (by decide)
        (by rw [hq1]; decide) (by rw [hq2]; decide) hq0
      have hT2 : T 2 = A 2 := hT_eq_mk 2 0 1 (by decide) (by decide) (by decide)
        (by rw [hq2]; decide) (by rw [hq0]; decide) hq1
      simp only [m₁, Fin.sum_univ_three, hT0, hT1, hT2]
  have honeway : ∀ (r : StableSet G →₀ ℕ) (a b c d : StableSet G),
      mdeg (Finsupp.single a 1 + Finsupp.single b 1) =
        mdeg (Finsupp.single c 1 + Finsupp.single d 1) →
      r + Finsupp.single a 1 + Finsupp.single b 1 = m₁ →
      r + Finsupp.single c 1 + Finsupp.single d 1 = m₁ := by
    intro r a b c d hmd hrab
    have hmdeg_eq : mdeg (r + Finsupp.single c 1 + Finsupp.single d 1) = mdeg m₁ := by
      rw [add_assoc, mdeg_add, ← hmd, ← mdeg_add, ← add_assoc, hrab]
    rcases hfiber _ hmdeg_eq with h1 | h2
    · exact h1
    · exfalso
      have hr_sum : r.sum (fun _ k => k) = 1 := by
        have htot : (r + Finsupp.single a 1 + Finsupp.single b 1).sum (fun _ k => k) =
            m₁.sum (fun _ k => k) := congrArg (fun f => f.sum (fun _ k => k)) hrab
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at htot
        have hm1_sum : m₁.sum (fun _ k => k) = 3 := by
          rw [← mdeg_none]
          simp [m₁, mdeg_finset_sum, mdeg_single, setDeg_none]
        omega
      have hr_ne : r ≠ 0 := by
        intro h0; rw [h0, Finsupp.sum_zero_index] at hr_sum; omega
      obtain ⟨S, hS_mem⟩ := Finsupp.support_nonempty_iff.mpr hr_ne
      have hS : r S ≠ 0 := Finsupp.mem_support_iff.mp hS_mem
      have hS1 : 1 ≤ m₁ S := by
        have := congrArg (· S) hrab
        simp only [Finsupp.add_apply] at this
        omega
      have hS2 : 1 ≤ m₂ S := by
        have := congrArg (· S) h2
        simp only [Finsupp.add_apply] at this
        omega
      have hSA : ∃ i : Fin 3, A i = S := by
        by_contra hnot; push Not at hnot
        have : m₁ S = 0 := by
          simp only [m₁, Finsupp.finsetSum_apply, Finsupp.single_apply]
          exact Finset.sum_eq_zero fun i _ => if_neg (hnot i)
        omega
      have hSB : ∃ j : Fin 3, B j = S := by
        by_contra hnot; push Not at hnot
        have : m₂ S = 0 := by
          simp only [m₂, Finsupp.finsetSum_apply, Finsupp.single_apply]
          exact Finset.sum_eq_zero fun j _ => if_neg (hnot j)
        omega
      rcases hSA with ⟨i, hi⟩
      rcases hSB with ⟨j, hj⟩
      exact hAB_ne i j (hi.trans hj.symm)
  exact not_quad_gen_of_isolated G m₁ m₂ hne hdeg (fun r a b c d hmd =>
    ⟨honeway r a b c d hmd, honeway r c d a b hmd.symm⟩) hquad

end OMA.P_arxiv_1911_12345_R1_H1

theorem OMA.solution : OMA.R_arxiv_1911_12345_R1.H1 := by
  intro K _ V _ G hG hquad
  exact ⟨OMA.P_arxiv_1911_12345_R1_H1.not_hasOddHole hG,
    OMA.P_arxiv_1911_12345_R1_H1.not_hasAntihole hG hquad,
    OMA.P_arxiv_1911_12345_R1_H1.not_hasOddStretcher hquad⟩

