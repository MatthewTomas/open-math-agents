import Mathlib

/-!
# A restriction on witnesses to MathOverflow 506281

This file proves a necessary condition. Existence remains open.
Earlier written arguments at https://lefttosolve.com/p/mo-506281 include
note 2516382 for the single additional prime and
notes 2511611 and 2511614 for two repeated odd primes with k ≥ 1.
This Lean proof treats all k ≥ 0 and combines the cases.
-/

open Finset
namespace CubeStudy

lemma binarySubset {k n : ℕ} (hn : n < 2^(k+1)) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 2^k) ∧ ∑ d ∈ s, d = n := by
  induction k generalizing n with
  | zero =>
    norm_num at hn
    interval_cases n
    · exact ⟨∅, by simp⟩
    · exact ⟨{1}, by simp⟩
  | succ k ih =>
    rw [pow_succ] at hn
    have hdiv : 2^k ∣ (2 : ℕ)^(k+1) := pow_dvd_pow 2 (by omega)
    by_cases h : n < 2^(k+1)
    · obtain ⟨s, hs, hsum⟩ := ih h
      exact ⟨s, fun d hd => (hs d hd).trans hdiv, hsum⟩
    · obtain ⟨s, hs, hsum⟩ := ih (n := n - 2^(k+1)) (by omega)
      have hnot : 2^(k+1) ∉ s := by
        intro hmem
        have hh := Nat.le_of_dvd (by positivity : 0 < (2 : ℕ)^k) (hs _ hmem)
        have hk : 0 < (2 : ℕ)^k := by positivity
        rw [pow_succ] at hh
        omega
      refine ⟨insert (2^(k+1)) s, ?_, ?_⟩
      · intro d hd
        rcases mem_insert.mp hd with rfl | hm
        · exact dvd_refl _
        · exact (hs d hm).trans hdiv
      · rw [sum_insert hnot, hsum]
        omega

lemma scaledSubset {k n m : ℕ} (hm : 0 < m) (hn : n < 2^(k+1)) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 2^k * m ∧ m ∣ d) ∧ ∑ d ∈ s, d = n * m := by
  obtain ⟨s, hs, hsum⟩ := binarySubset hn
  refine ⟨s.image (fun x => x * m), ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    exact ⟨Nat.mul_dvd_mul_right (hs x hx) m, Nat.dvd_mul_left m x⟩
  · rw [sum_image, ← sum_mul, hsum]
    intro a _ b _ hab
    exact Nat.mul_right_cancel hm hab

lemma odd_not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hop : Odd p) (k : ℕ) :
    ¬ p ∣ 2^k := by
  intro h
  have hp' := hp.two_le
  have h₂ := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
  obtain ⟨j, hj⟩ := hop
  omega

lemma stackedSubset {k e p : ℕ} (hp : p.Prime) (hop : Odd p) (f : ℕ → ℕ)
    (hf : ∀ i < e, f i < 2^(k+1)) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 2^k * p^e ∧ ¬ p^e ∣ d) ∧
        ∑ d ∈ s, d = ∑ i ∈ range e, f i * p^i := by
  induction e with
  | zero => exact ⟨∅, by simp⟩
  | succ e ih =>
    have hp0 := hp.pos
    have he : 0 < p^e := by positivity
    obtain ⟨s, hs, hsum⟩ := ih (fun i hi => hf i (by omega))
    obtain ⟨t, ht, htot⟩ := scaledSubset he (hf e (by omega))
    have hst : Disjoint s t := disjoint_left.mpr fun d hd hd' => (hs d hd).2 (ht d hd').2
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro d hd
      have hdiv : d ∣ 2^k * p^e := by
        rcases mem_union.mp hd with h | h
        · exact (hs d h).1
        · exact (ht d h).1
      constructor
      · rw [pow_succ, ← mul_assoc]
        exact hdiv.trans (Nat.dvd_mul_right _ _)
      · intro h
        have hh := h.trans hdiv
        rw [pow_succ'] at hh
        exact odd_not_dvd_two_pow hp hop k (Nat.dvd_of_mul_dvd_mul_right he hh)
    · rw [sum_union hst, hsum, htot, sum_range_succ]

theorem blocks {k e p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p)
    (hoq : Odd q) (hne : p ≠ q) (he : 0 < e) (f : ℕ → ℕ)
    (hf : ∀ i < e, f i < 2^(k+1)) (hb : b < 2^(k+1)) :
    ∃ s ⊆ (2^k * p^e * q).properDivisors,
      ∑ d ∈ s, d = (∑ i ∈ range e, f i * p^i) + b*q := by
  have hq0 := hq.pos
  have hp0 := hp.pos
  have hpe := Nat.one_lt_pow he.ne' hp.one_lt
  obtain ⟨s, hs, hsum⟩ := stackedSubset hp hop f hf
  obtain ⟨t, ht, htot⟩ := scaledSubset hq0 hb
  have hst : Disjoint s t := by
    refine disjoint_left.mpr ?_
    intro d hd hd'
    rcases hq.dvd_mul.mp ((ht d hd').2.trans (hs d hd).1) with h | h
    · exact odd_not_dvd_two_pow hq hoq k h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)).symm
  refine ⟨s ∪ t, ?_, ?_⟩
  · intro d hd
    rw [Nat.mem_properDivisors]
    rcases mem_union.mp hd with h | h
    · have hd' := (hs d h).1
      have hpos : 0 < 2^k * p^e := by positivity
      exact ⟨hd'.trans (Nat.dvd_mul_right _ _),
        (Nat.le_of_dvd hpos hd').trans_lt (lt_mul_of_one_lt_right hpos hq.one_lt)⟩
    · rw [mul_right_comm]
      have hd' := (ht d h).1
      have hpos : 0 < 2^k * q := by positivity
      exact ⟨hd'.trans (Nat.dvd_mul_right _ _),
        (Nat.le_of_dvd hpos hd').trans_lt (lt_mul_of_one_lt_right hpos hpe)⟩
  · rw [sum_union hst, hsum, htot]

theorem two_mul_p {k p : ℕ} (hp : p.Prime) (hop : Odd p) (hlt : p < 2^(k+1)) :
    ∃ s ⊆ (2^k * p).properDivisors, ∑ d ∈ s, d = 2^k * p := by
  have hpos : 0 < (2 : ℕ)^k := by positivity
  obtain ⟨s, hs, hsum⟩ := binarySubset hlt
  have hn : (2 : ℕ)^k - 1 < 2^(k+1) := by rw [pow_succ]; omega
  obtain ⟨t, ht, htot⟩ := scaledSubset hp.pos hn
  have hst : Disjoint s t := disjoint_left.mpr fun d hd hd' =>
    odd_not_dvd_two_pow hp hop k ((ht d hd').2.trans (hs d hd))
  refine ⟨s ∪ t, ?_, ?_⟩
  · intro d hd
    rw [Nat.mem_properDivisors]
    rcases mem_union.mp hd with h | h
    · exact ⟨(hs d h).trans (Nat.dvd_mul_right _ _),
        (Nat.le_of_dvd hpos (hs d h)).trans_lt (lt_mul_of_one_lt_right hpos hp.one_lt)⟩
    · have hle : d ≤ ∑ x ∈ t, x := single_le_sum (f := fun x : ℕ => x)
        (fun _ _ => Nat.zero_le _) h
      rw [htot] at hle
      exact ⟨(ht d h).1, hle.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hp.pos)⟩
  · rw [sum_union hst, hsum, htot, ← one_add_mul, show 1 + ((2 : ℕ)^k - 1) = 2^k by omega]

end CubeStudy


namespace CubeStudy

lemma lift_pseudoperfect {m n : ℕ} (hm : m.Pseudoperfect) (hd : m ∣ n)
    (hn : 0 < n) : n.Pseudoperfect := by
  obtain ⟨hpos, s, hs, hsum⟩ := hm
  obtain ⟨t, rfl⟩ := hd
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
  refine ⟨hn, s.image (fun x => x * t), ?_, ?_⟩
  · intro d h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    obtain ⟨hdv, hlt⟩ := Nat.mem_properDivisors.mp (hs hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hdv t, Nat.mul_lt_mul_of_pos_right hlt ht⟩
  · rw [sum_image, ← sum_mul, hsum]
    intro a _ b _ hab
    exact Nat.mul_right_cancel ht hab

lemma smaller_deficient {m n : ℕ} (hw : n.Weird)
    (hprim : ∀ d ∈ n.properDivisors, ¬ d.Weird) (hd : m ∣ n) (hlt : m < n) :
    (∑ d ∈ m.divisors, d) < 2 * m := by
  have hmem := Nat.mem_properDivisors.mpr ⟨hd, hlt⟩
  have hmp := Nat.pos_of_mem_properDivisors hmem
  have hnp : ¬m.Pseudoperfect := fun h => hw.2 (lift_pseudoperfect h hd hw.pos)
  have hna : ¬m.Abundant := fun h => hprim _ hmem ⟨h, hnp⟩
  have hdef := (Nat.deficient_iff_not_abundant_and_not_perfect hmp.ne').mpr
    ⟨hna, fun h => hnp h.pseudoperfect⟩
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hdef
  omega

lemma large_prime {k n p : ℕ} (hp : p.Prime) (hop : Odd p) (hw : n.Weird)
    (hd : 2^k * p ∣ n) : 2^(k+1) < p := by
  by_contra! h
  have hp0 := hp.pos
  have hlt : p < 2^(k+1) := by
    obtain ⟨j, hj⟩ := hop
    rw [pow_succ] at h ⊢
    omega
  exact hw.2 (lift_pseudoperfect ⟨by positivity, two_mul_p hp hop hlt⟩ hd hw.pos)

lemma sigma_block {k e p q M : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (hM : M + 1 = 2^(k+1)) :
    (∑ d ∈ (2^k * p^e * q).divisors, d) =
      M * (p * (∑ j ∈ range e, p^j) + 1) * (q + 1) := by
  have hp2 : 2 ≠ p := by
    obtain ⟨j, hj⟩ := hop
    omega
  have hq2 : 2 ≠ q := by
    obtain ⟨j, hj⟩ := hoq
    omega
  have hcp := ((Nat.coprime_primes Nat.prime_two hp).mpr hp2).pow_left k
  have hcq := ((Nat.coprime_primes Nat.prime_two hq).mpr hq2).pow_left k
  have hpq := ((Nat.coprime_primes hp hq).mpr hne).pow_left e
  have hs2 : ArithmeticFunction.sigma 1 (2^k) = M := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
      Nat.geomSum_eq (le_refl 2), ← hM]
    simp
  have hsq : ArithmeticFunction.sigma 1 q = q + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, hq.divisors, sum_insert (by simp [hq.ne_one.symm]),
      sum_singleton, add_comm]
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcq.mul_left hpq),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcp.pow_right e),
    hs2, hsq, ArithmeticFunction.sigma_one_apply_prime_pow hp, geom_sum_succ]

lemma excess_formula {k e p q M δ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (hM : M + 1 = 2^(k+1)) (hδ : δ + (M + 1) = p) :
    (∑ d ∈ (2^k * p^e * q).divisors, d) + δ*q*(∑ j ∈ range e, p^j) + q =
      2 * (2^k * p^e * q) + M*p*(∑ j ∈ range e, p^j) + M := by
  rw [sigma_block hp hq hop hoq hne hM]
  have hge : p * (∑ j ∈ range e, p^j) + 1 = (∑ j ∈ range e, p^j) + p^e := by
    rw [← geom_sum_succ, sum_range_succ]
  rw [pow_succ] at hM
  generalize (∑ j ∈ range e, p^j) = S at hge ⊢
  generalize p^e = r at hge ⊢
  generalize (2:ℕ)^k = B at hM ⊢
  zify at hM hδ hge ⊢
  linear_combination q * r * hM + q * S * hδ + q * (M + 1) * hge

lemma excess_rewrite {k e p q M T : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (hM : M + 1 = 2^(k+1)) (hpM : M + 1 < p)
    (hT : T + (p - (M+1))*q = M*p) :
    (∑ d ∈ (2^k * p^e * q).divisors, d) + q =
      2 * (2^k * p^e * q) + T*(∑ j ∈ range e, p^j) + M := by
  have h := excess_formula (e := e) hp hq hop hoq hne hM (Nat.sub_add_cancel hpM.le)
  rw [← hT, add_mul] at h
  omega

theorem bridge {k e p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p)
    (hoq : Odd q) (hne : p ≠ q) (he : 3 ≤ e) (hw : (2^k * p^e * q).Weird)
    (hprim : ∀ n ∈ (2^k * p^e * q).properDivisors, ¬ n.Weird) :
    ∃ M T : ℕ, M + 1 = 2^(k+1) ∧ M + 1 < p ∧ 2 ≤ T ∧
      T + (p-(M+1))*q = M*p ∧ T*(p+1)+M < q ∧
      ∀ s ⊆ (2^k*p^e*q).properDivisors,
        (∑ x ∈ s, x) + q ≠ T*(∑ j ∈ range e, p^j)+M := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  let M : ℕ := 2^(k+1) - 1
  have hM : M + 1 = 2^(k+1) := Nat.sub_add_cancel (show 0 < (2 : ℕ)^(k+1) by positivity)
  have hpM : M + 1 < p := by
    rw [hM]
    apply large_prime hp hop hw
    have hpp : p ∣ p^e := dvd_pow_self _ (by omega)
    exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul_left _ hpp) q
  have hqM : M + 1 < q := by
    rw [hM]
    apply large_prime hq hoq hw
    exact Nat.mul_dvd_mul_right (Nat.dvd_mul_right _ _) q
  have hmp : (p - (M+1))*q < M*p := by
    have ha := Nat.abundant_iff_sum_divisors.mp hw.1
    have h := excess_formula (e := e) hp hq hop hoq hne hM (Nat.sub_add_cancel hpM.le)
    by_contra! hle
    have hmul := Nat.mul_le_mul_right (∑ j ∈ range e, p^j) hle
    omega
  let T := M*p - (p - (M+1))*q
  have hT : T + (p - (M+1))*q = M*p := Nat.sub_add_cancel hmp.le
  have ht2 : 2 ≤ T := by
    have h2 : M + 1 = 2^k * 2 := hM.trans (pow_succ _ _)
    have hm : Odd M := Nat.odd_iff.mpr (by omega)
    have hop' := Nat.odd_iff.mp hop
    have hd : Odd (p - (M+1)) := Nat.odd_iff.mpr (by omega)
    have h1 := Nat.odd_iff.mp (hm.mul hop)
    have h3 := Nat.odd_iff.mp (hd.mul hoq)
    omega
  refine ⟨M, T, hM, hpM, ht2, hT, ?_, ?_⟩
  · have hdiv : 2^k * p^2 * q ∣ 2^k * p^e * q :=
      Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ (pow_dvd_pow p (by omega))) _
    have hlt : 2^k * p^2 * q < 2^k * p^e * q :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_right hp.one_lt (by omega)) (by positivity)) hq0
    have hdef := smaller_deficient hw hprim hdiv hlt
    have h := excess_rewrite (e := 2) hp hq hop hoq hne hM hpM hT
    have hg : (∑ j ∈ range 2, p^j) = p + 1 := by simp [sum_range_succ, add_comm]
    rw [hg] at h
    omega
  · intro s hs hsum
    have h := excess_rewrite (e := e) hp hq hop hoq hne hM hpM hT
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
    have hdiff := sum_sdiff (f := fun x : ℕ => x) hs
    apply hw.2
    refine ⟨hw.pos, _ \ s, sdiff_subset, ?_⟩
    omega

end CubeStudy

namespace CubeStudy

def geo (p e : ℕ) : ℕ := ∑ i ∈ range e, p^i

lemma geo_power (p e : ℕ) : p^e + geo p e = p * geo p e + 1 := by
  unfold geo
  rw [← geom_sum_succ, geom_sum_succ']

lemma geo_two (p : ℕ) : geo p 2 = p + 1 := by
  simp [geo, sum_range_succ, add_comm]

lemma geo_three (p : ℕ) : geo p 3 = p^2 + p + 1 := by
  simp [geo, sum_range_succ]
  ring

lemma sigma_rectangle {k e f p q M : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) (hM : M + 1 = 2^(k+1)) :
    (∑ x ∈ (2^k * p^e * q^f).divisors, x) =
      M * (p * geo p e + 1) * (q * geo q f + 1) := by
  have hp2 : 2 ≠ p := by
    obtain ⟨j, hj⟩ := hop
    omega
  have hq2 : 2 ≠ q := by
    obtain ⟨j, hj⟩ := hoq
    omega
  have hcp := ((Nat.coprime_primes Nat.prime_two hp).mpr hp2).pow_left k
  have hcq := ((Nat.coprime_primes Nat.prime_two hq).mpr hq2).pow_left k
  have hpq := ((Nat.coprime_primes hp hq).mpr hne).pow_left e
  have hs2 : ArithmeticFunction.sigma 1 (2^k) = M := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
      Nat.geomSum_eq (le_refl 2), ← hM]
    simp
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((hcq.mul_left hpq).pow_right f),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcp.pow_right e),
    hs2, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    ArithmeticFunction.sigma_one_apply_prime_pow hq, geom_sum_succ, geom_sum_succ]
  rfl

lemma rectangle_balance {k e f p q M d b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) (hM : M + 1 = 2^(k+1))
    (hd : d + (M+1) = p) (hb : b + (M+1) = q) :
    (∑ x ∈ (2^k*p^e*q^f).divisors, x) + d*b*geo p e*geo q f + d*geo p e + b*geo q f + 1 =
       2*(2^k*p^e*q^f) + M*(M+1)*geo p e*geo q f := by
  have hB : 2*(2^k*p^e*q^f) = (M+1)*p^e*q^f := by rw [hM, pow_succ]; ring
  rw [sigma_rectangle hp hq hop hoq hne hM, hB]
  have hge := geo_power p e
  have hgf := geo_power q f
  generalize geo p e = K at hge ⊢
  generalize geo q f = S at hgf ⊢
  generalize p^e = P at hge ⊢
  generalize q^f = Q at hgf ⊢
  zify at hd hb hge hgf ⊢
  have hP : (P : ℤ) = p * (K : ℤ) + 1 - K := by linarith only [hge]
  have hQ : (Q : ℤ) = q * (S : ℤ) + 1 - S := by linarith only [hgf]
  rw [hP, hQ, ← hd, ← hb]
  ring

lemma rectangle_excess {k e f p q M d b W : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) (hM : M + 1 = 2^(k+1))
    (hd : d + (M+1) = p) (hb : b + (M+1) = q) (hW : W + d*b = M*(M+1)) :
    (∑ x ∈ (2^k*p^e*q^f).divisors, x) + d*geo p e + b*geo q f + 1 =
       2*(2^k*p^e*q^f) + W*geo p e*geo q f := by
  have h := rectangle_balance (e := e) (f := f) hp hq hop hoq hne hM hd hb
  rw [← hW, add_mul, add_mul] at h
  omega

lemma rectangle_gaps {k e f p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) (he : 0 < e) (hf : 0 < f)
    (hw : (2^k*p^e*q^f).Weird)
    (hprim : ∀ n ∈ (2^k*p^e*q^f).properDivisors, ¬ n.Weird) :
    ∃ M d b W : ℕ, M + 1 = 2^(k+1) ∧ d + (M+1) = p ∧ b + (M+1) = q ∧
      0 < d ∧ 0 < b ∧ 0 < W ∧ W + d*b = M*(M+1) ∧
      d*geo p e + b*geo q f + 1 < W*geo p e*geo q f ∧
      ∀ i j : ℕ, i ≤ e → j ≤ f → i+j < e+f →
        W*geo p i*geo q j ≤ d*geo p i + b*geo q j := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  let M : ℕ := 2^(k+1) - 1
  have hM : M + 1 = 2^(k+1) := Nat.sub_add_cancel (show 0 < (2 : ℕ)^(k+1) by positivity)
  have hpM : M + 1 < p := by
    rw [hM]
    apply large_prime hp hop hw
    exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul_left _ (dvd_pow_self p he.ne')) _
  have hqM : M + 1 < q := by
    rw [hM]
    apply large_prime hq hoq hw
    exact (Nat.mul_dvd_mul_left _ (dvd_pow_self q hf.ne')).trans
      (Nat.mul_dvd_mul_right (Nat.dvd_mul_right _ _) _)
  let d := p - (M+1)
  let b := q - (M+1)
  have hd : d + (M+1) = p := Nat.sub_add_cancel hpM.le
  have hb : b + (M+1) = q := Nat.sub_add_cancel hqM.le
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  have hdb : d*b < M*(M+1) := by
    have h := rectangle_balance (e := e) (f := f) hp hq hop hoq hne hM hd hb
    by_contra! hle
    have hmul := Nat.mul_le_mul_right (geo q f) (Nat.mul_le_mul_right (geo p e) hle)
    omega
  let W := M*(M+1) - d*b
  have hW : W + d*b = M*(M+1) := Nat.sub_add_cancel hdb.le
  refine ⟨M, d, b, W, hM, hd, hb, by omega, by omega, by omega, hW, ?_, ?_⟩
  · have h := rectangle_excess (e := e) (f := f) hp hq hop hoq hne hM hd hb hW
    omega
  · intro i j hi hj hij
    have hdiv : 2^k*p^i*q^j ∣ 2^k*p^e*q^f :=
      mul_dvd_mul (Nat.mul_dvd_mul_left _ (pow_dvd_pow p hi)) (pow_dvd_pow q hj)
    have hlt : 2^k*p^i*q^j < 2^k*p^e*q^f := by
      rcases lt_or_eq_of_le hi with hi' | rfl
      · have hle : q^j ≤ q^f := Nat.pow_le_pow_right hq0 hj
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt hi') (by positivity))
          (by positivity)) (Nat.mul_le_mul_left _ hle)
      · exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt (by omega))
          (by positivity)
    have hdef := smaller_deficient hw hprim hdiv hlt
    have h := rectangle_excess (e := i) (f := j) hp hq hop hoq hne hM hd hb hW
    omega

lemma excess_three_two {M d b p q : ℕ}
    (hd : d + (M+1) = p) (hb : b + (M+1) = q)
    (hdpos : 0 < d) (hpq : p < q) (hdb : d*b < M*(M+1)) :
    d*geo p 3 + b*geo q 2 < geo p 3 * geo q 2 := by
  have hb' : b < M*(M+1) := lt_of_le_of_lt (Nat.le_mul_of_pos_left b hdpos) hdb
  have hK : b + (M+1) ≤ geo p 3 := by
    rw [geo_three]
    have hmp : M+1 ≤ p := by omega
    have hh := Nat.mul_le_mul hmp hmp
    nlinarith
  have hS : d + (M+1) ≤ geo q 2 := by
    rw [geo_two]
    omega
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show b ≤ geo p 3 by omega)
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show d ≤ geo q 2 by omega)
  have hprod := Nat.mul_le_mul (show M+1 ≤ u by omega) (show M+1 ≤ v by omega)
  rw [hu, hv]
  nlinarith

lemma no_higher_ordered {k e f p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hpq : p < q)
    (he : 2 ≤ e) (hf : 2 ≤ f) (hef : 6 ≤ e+f) :
    ¬ ((2^k*p^e*q^f).Weird ∧
      ∀ n ∈ (2^k*p^e*q^f).properDivisors, ¬ n.Weird) := by
  rintro ⟨hw, hprim⟩
  obtain ⟨M,d,b,W,hM,hd,hb,hdpos,_,hWpos,hW,ha,hgap⟩ :=
    rectangle_gaps hp hq hop hoq hpq.ne (by omega) (by omega) hw hprim
  rcases eq_or_lt_of_le he with h | h
  · subst e
    have hwb : b < W*geo p 2 := by
      by_contra! hle
      have hh := Nat.mul_le_mul_right (geo q f) hle
      omega
    have hdef := hgap 2 3 (by omega) (by omega) (by omega)
    have hmul := Nat.mul_le_mul_right (geo q 3) (show b + 1 ≤ W*geo p 2 from hwb)
    rw [add_mul, one_mul] at hmul
    have hlt : d*geo p 2 < geo q 3 := by
      rw [geo_two, geo_three]
      have hh := Nat.mul_le_mul (show d ≤ q by omega) (show p+1 ≤ q by omega)
      nlinarith
    omega
  · have hdef := hgap 3 2 h hf (by omega)
    have hlt := excess_three_two hd hb hdpos hpq (by omega)
    have hmul := Nat.mul_le_mul_right (geo q 2)
      (Nat.le_mul_of_pos_left (geo p 3) hWpos)
    omega

theorem no_primitive_weird_higher {k e f p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (he : 2 ≤ e) (hf : 2 ≤ f) (hef : 6 ≤ e+f) :
    ¬ ((2^k*p^e*q^f).Weird ∧
      ∀ n ∈ (2^k*p^e*q^f).properDivisors, ¬ n.Weird) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact no_higher_ordered hp hq hop hoq h he hf hef
  · rw [mul_right_comm (2^k) (p^e) (q^f)]
    exact no_higher_ordered hq hp hoq hop h hf he (by omega)

end CubeStudy

namespace CubeStudy

lemma cubic_dimensions {k s l M d b W : ℕ} (hl : l.Prime) (hos : Odd s)
    (hol : Odd l) (hsl : s < l) (hM : M+1 = 2^(k+1))
    (hd : d+(M+1) = s) (hb : b+(M+1) = l) (hdpos : 0 < d) (hWpos : 0 < W)
    (hwd : W ≤ d) (hW : W+d*b = M*(M+1)) :
    3 ≤ d ∧ d+3 ≤ M+1 ∧ 8 ≤ M+1 := by
  have h2 := hM.trans (pow_succ 2 k)
  have hsodd := Nat.odd_iff.mp hos
  have hlodd := Nat.odd_iff.mp hol
  have hdM : d < M := by
    by_contra! hh
    have h := Nat.mul_le_mul hh (show M+1 ≤ b by omega)
    omega
  have hdu : d+3 ≤ M+1 := by omega
  have hd3 : 3 ≤ d := by
    by_contra! hh
    have hd1 : d = 1 := by omega
    have hfac : l = M*(M+2) := by
      rw [hd1, one_mul] at hW
      have hw1 : W = 1 := by omega
      nlinarith only [hb, hW, hw1]
    have hdiv : M ∣ l := ⟨M+2, hfac⟩
    rcases (Nat.dvd_prime hl).mp hdiv with h | h <;> omega
  refine ⟨hd3, hdu, ?_⟩
  have hk : 3 ≤ k+1 := by
    by_contra! h
    have h4 := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ 2 by omega)
    omega
  rw [hM]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hk

lemma cube_excess_estimate {P Q D A W x : ℕ} (hQ : A + 2 ≤ Q)
    (hfull : W*(P^2+P+1)*(Q+1) = x + D*(P^2+P+1) + A*(Q+1) + 1)
    (hdef : W*(P+1)*(Q+1) ≤ D*(P+1) + A*(Q+1)) :
    x ≤ P*Q^2 ∧ ∃ T : ℕ, 1 ≤ T ∧ W*(Q+1) = D+T ∧ T*(P+1) ≤ A*(Q+1) ∧
      x + A*(Q+1) + 1 = T*(P^2+P+1) := by
  have hwd : D < W*(Q+1) := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right (P^2+P+1) h
    rw [mul_right_comm W] at hfull
    omega
  obtain ⟨T, hT⟩ := Nat.exists_eq_add_of_le hwd.le
  rw [mul_right_comm W, hT, add_mul] at hfull hdef
  have htd : T*(P+1) ≤ A*(Q+1) := by omega
  have htx : x + A*(Q+1) + 1 = T*(P^2+P+1) := by omega
  refine ⟨?_, T, by omega, hT, htd, htx⟩
  have hu : A*(Q+1) ≤ Q^2 := by
    have hmul := Nat.mul_le_mul_right (Q+1) hQ
    nlinarith only [hmul]
  have htp : T*P ≤ Q^2 := by
    rw [mul_add, mul_one] at htd
    omega
  have hmul := Nat.mul_le_mul_left P htp
  nlinarith only [hmul, htd, htx]

lemma cubic_smallest {k s l M d b W x : ℕ} (hl : l.Prime) (hos : Odd s)
    (hol : Odd l) (hsl : s < l) (hM : M+1 = 2^(k+1))
    (hd : d+(M+1) = s) (hb : b+(M+1) = l) (hdpos : 0 < d) (hWpos : 0 < W)
    (hW : W+d*b = M*(M+1))
    (hfull : W*(s^2+s+1)*(l+1) = x + d*(s^2+s+1) + b*(l+1) + 1)
    (h22 : W*(s+1)*(l+1) ≤ d*(s+1) + b*(l+1))
    (h31 : W*(s^2+s+1) ≤ d*(s^2+s+1) + b) :
    W ≤ d ∧ M*l ≤ 2*x ∧ x ≤ s*l^2 := by
  have hm0 : 1 ≤ M := by
    have h2 := hM.trans (pow_succ 2 k)
    omega
  have hms : M+1 ≤ s := by omega
  have hs2 := Nat.mul_le_mul hms hms
  have hwd : W ≤ d := by
    have hle := Nat.le_mul_of_pos_left b hdpos
    have hkb : b < s^2+s+1 := by nlinarith only [hW, hle, hs2, hWpos]
    by_contra! hh
    have hmul := Nat.mul_le_mul_right (s^2+s+1) (show d+1 ≤ W from hh)
    rw [add_mul, one_mul] at hmul
    omega
  have hu := (cube_excess_estimate (show b+2 ≤ l by omega) hfull h22).1
  refine ⟨hwd, ?_, hu⟩
  obtain ⟨hd3, hdM, _⟩ := cubic_dimensions hl hos hol hsl hM hd hb hdpos hWpos hwd hW
  have h2b := Nat.mul_le_mul_right b (show 2 ≤ d by omega)
  have hk : 2*b+(M+1) ≤ s^2+s+1 := by nlinarith only [h2b, hW, hs2, hms]
  have hkl := Nat.mul_le_mul_right (l+1) hk
  have hdl := Nat.mul_le_mul_right (s^2+s+1) (show 2*d ≤ l+1 by omega)
  have hpos := Nat.mul_le_mul_right (l+1) (Nat.le_mul_of_pos_left (s^2+s+1) hWpos)
  nlinarith only [hfull, hkl, hdl, hpos, hm0]

lemma cubic_largest {k s l M d b W x : ℕ} (hl : l.Prime) (hos : Odd s)
    (hol : Odd l) (hsl : s < l) (hM : M+1 = 2^(k+1))
    (hd : d+(M+1) = s) (hb : b+(M+1) = l) (hdpos : 0 < d) (hWpos : 0 < W)
    (hW : W+d*b = M*(M+1))
    (hfull : W*(l^2+l+1)*(s+1) = x + b*(l^2+l+1) + d*(s+1) + 1)
    (h22 : W*(l+1)*(s+1) ≤ b*(l+1) + d*(s+1)) :
    W ≤ d ∧ M*l ≤ 2*x ∧ x ≤ s*l^2 := by
  have hm0 : 1 ≤ M := by
    have h2 := hM.trans (pow_succ 2 k)
    omega
  obtain ⟨hu, T, ht, htdef, htbound, hx⟩ :=
    cube_excess_estimate (show d+2 ≤ s by omega) hfull h22
  have hwd : W ≤ d := by
    have htl := Nat.le_mul_of_pos_left (l+1) ht
    have htd : T ≤ d := by
      have hle := Nat.mul_le_mul_left T (show s+1 ≤ l+1 by omega)
      exact Nat.le_of_mul_le_mul_right (hle.trans htbound) (by omega)
    by_contra! hh
    have hmul := Nat.mul_le_mul_right (s+1) (show d+1 ≤ W from hh)
    rw [add_mul, one_mul] at hmul
    omega
  refine ⟨hwd, ?_, ?_⟩
  · obtain ⟨_, hdM, _⟩ := cubic_dimensions hl hos hol hsl hM hd hb hdpos hWpos hwd hW
    have hle := Nat.le_mul_of_pos_left (l^2+l+1) ht
    have hdl := Nat.mul_le_mul (show 2*d ≤ l by omega) (show s+1 ≤ l from hsl)
    have hml := Nat.mul_le_mul_right l (show M ≤ l by omega)
    nlinarith only [hle, hdl, hml, hx]
  · have hsl' := Nat.mul_le_mul_left (l*s) hsl.le
    nlinarith only [hu, hsl']

theorem cubic_bounds {k e f s l : ℕ} (hs : s.Prime) (hl : l.Prime)
    (hos : Odd s) (hol : Odd l) (hsl : s < l)
    (hef : (e=3 ∧ f=2) ∨ (e=2 ∧ f=3)) (hw : (2^k*s^e*l^f).Weird)
    (hprim : ∀ n ∈ (2^k*s^e*l^f).properDivisors, ¬ n.Weird) :
    ∃ M d b W x : ℕ, M+1 = 2^(k+1) ∧ d+(M+1) = s ∧ b+(M+1) = l ∧
      0 < d ∧ 0 < W ∧ W ≤ d ∧ W+d*b = M*(M+1) ∧ M*l ≤ 2*x ∧ x ≤ s*l^2 ∧
      ∀ u ⊆ (2^k*s^e*l^f).properDivisors, (∑ a ∈ u, a) ≠ x := by
  obtain ⟨M,d,b,W,hM,hd,hb,hdpos,_,hWpos,hW,_,hgap⟩ :=
    rectangle_gaps hs hl hos hol hsl.ne (by omega) (by omega) hw hprim
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (Nat.abundant_iff_sum_divisors.mp hw.1).le
  have hfull : W*geo s e*geo l f = x + d*geo s e + b*geo l f + 1 := by
    have h := rectangle_excess (e := e) (f := f) hs hl hos hol hsl.ne hM hd hb hW
    omega
  have h22 := hgap 2 2 (by omega) (by omega) (by omega)
  rw [geo_two, geo_two] at h22
  have hbounds : W ≤ d ∧ M*l ≤ 2*x ∧ x ≤ s*l^2 := by
    rcases hef with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have h31 := hgap 3 1 (by omega) (by omega) (by omega)
      rw [geo_three, geo_two] at hfull
      rw [geo_three, show geo l 1 = 1 by simp [geo], mul_one, mul_one] at h31
      exact cubic_smallest hl hos hol hsl hM hd hb hdpos hWpos hW hfull h22 h31
    · rw [geo_two, geo_three, mul_right_comm W, add_right_comm x] at hfull
      rw [mul_right_comm W, add_comm (d*(s+1))] at h22
      exact cubic_largest hl hos hol hsl hM hd hb hdpos hWpos hW hfull h22
  refine ⟨M,d,b,W,x,hM,hd,hb,hdpos,hWpos,hbounds.1,hW,hbounds.2.1,hbounds.2.2,?_⟩
  intro u hu hsum
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hx
  have hdiff := sum_sdiff (f := fun a : ℕ => a) hu
  apply hw.2
  refine ⟨hw.pos, _ \ u, sdiff_subset, ?_⟩
  omega

end CubeStudy

open Finset
namespace CubeStudy

/-- The d+1 choices of quotient occupy different residue classes. -/
private theorem choose_digit {p q M d C : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hd : M+1+d = p) (hd0 : 0 < d)
    (x a : ℕ → ℕ) (ha : ∀ j ≤ d, a j ≤ M+1)
    (hai : ∀ j ≤ d, ∀ l ≤ d, a j = a l → j = l)
    (hcon : ∀ j ≤ d, x j + a j*q ≡ C [MOD p]) :
    ∃ j ≤ d, x j % p < M+1 := by
  by_contra! hf
  have hs : #(range (d+1)) ≤ #(Ico (M+1) p) := by
    refine card_le_card_of_injOn (fun j => x j % p) ?_ ?_
    · intro j hj
      exact mem_Ico.mpr ⟨hf j (Nat.le_of_lt_succ (mem_range.mp hj)), Nat.mod_lt _ hp.pos⟩
    · intro j hj l hl hjl
      have h₁ := Nat.le_of_lt_succ (mem_range.mp hj)
      have h₂ := Nat.le_of_lt_succ (mem_range.mp hl)
      have hm : x j ≡ x l [MOD p] := hjl
      have hmul := hm.add_left_cancel ((hcon j h₁).trans (hcon l h₂).symm)
      have h := Nat.ModEq.cancel_right_of_coprime ((Nat.coprime_primes hp hq).mpr hne) hmul
      exact hai j h₁ l h₂ (h.eq_of_lt_of_lt (by have := ha j h₁; omega)
        (by have := ha l h₂; omega))
  rw [card_range, Nat.card_Ico] at hs
  omega

set_option maxHeartbeats 600000 in
/-- Fit the low three powers of p and one extra q block. -/
theorem fit {p q M T : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hmp : M+1 < p) (ht : 2 ≤ T) (heq : T + (p-(M+1))*q = M*p)
    (hc : T*(p+1)+M < q) :
    T ≤ M ∧ ∃ u v w b : ℕ, u ≤ M ∧ v ≤ M ∧ w ≤ M ∧ b ≤ M ∧
      u + v*p + w*p^2 + b*q + q = T*(1+p+p^2)+M := by
  let d := p-(M+1)
  let C := T*(p+1)+M
  have hd : M+1+d = p := by unfold d; omega
  have hd0 : 0 < d := by omega
  have hq0 := hq.pos
  have hp0 := hp.pos
  change T + d*q = M*p at heq
  change C < q at hc
  have htd : T*d < M := by
    apply Nat.lt_of_mul_lt_mul_right (a := p)
    have h := Nat.mul_lt_mul_of_pos_left (show T*p < q by unfold C at hc; nlinarith) hd0
    nlinarith
  have htm : T ≤ M := by nlinarith
  have hdm : 2*d < M := by nlinarith
  have hdq : d*q < (M+1)*p := by nlinarith
  let L := C + d*p
  let N := L + p^2
  have hL : L + (M+1)*p = C + p^2 := by unfold L; nlinarith
  have hN : N + (M+1)*p = C + 2*p^2 := by unfold N; omega
  have hNq : N < (M+1)*q := by
    have h₁ : N ≤ C + 2*M*p := by unfold N L; nlinarith
    have h₂ : 2*p < q := by unfold C at hc; nlinarith
    nlinarith [Nat.mul_le_mul_left M h₂.le]
  have hsep : L/q+d ≤ N/q := by
    apply (Nat.le_div_iff_mul_le hq0).mpr
    have hup : L/q*q + d*q < L + (M+1)*p := by
      exact Nat.add_lt_add_of_le_of_lt (Nat.div_mul_le_self L q) hdq
    have hnp : C+p^2 ≤ N := by unfold N L; omega
    rw [add_mul]; omega
  let a (j : ℕ) := if j < d then L/q+1+j else N/q+1
  let i (j : ℕ) := if j < d then 1 else 2
  have ha (j : ℕ) : a j ≤ M+1 := by
    have := (Nat.div_lt_iff_lt_mul hq0).mpr hNq
    unfold a; split <;> omega
  have hai : ∀ j ≤ d, ∀ l ≤ d, a j = a l → j = l := by
    intro j hj l hl
    unfold a; split <;> split <;> omega
  let x (j : ℕ) := C+i j*p^2-a j*q
  have bounds (j : ℕ) : x j + a j*q = C+i j*p^2 ∧ x j < (M+1)*p := by
    have hwin : a j*q ≤ C+i j*p^2 ∧ C+i j*p^2 < a j*q+(M+1)*p := by
      by_cases hj : j < d
      · have hu : L/q*q + (1+j)*q ≤ L+d*q :=
          Nat.add_le_add (Nat.div_mul_le_self L q) (Nat.mul_le_mul_right q (by omega : 1+j ≤ d))
        have hl := Nat.lt_div_mul_add (a := L) hq0
        simp only [a, i, if_pos hj, one_mul, add_mul] at *
        omega
      · have hu := Nat.div_mul_le_self N q
        have hl := Nat.lt_div_mul_add (a := N) hq0
        have hqle := Nat.mul_le_mul_right q hd0
        simp only [a, i, if_neg hj, add_mul, one_mul] at *
        omega
    unfold x; omega
  have hcon (j : ℕ) (_ : j ≤ d) : x j + a j*q ≡ C [MOD p] := by
    rw [(bounds j).1, pow_two, ← mul_assoc]
    show (C + i j*p*p)%p = C%p
    rw [Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod]
  obtain ⟨j, hj, hm⟩ := choose_digit hp hq hne hd hd0 x a (fun j _ => ha j) hai hcon
  have hi : i j ≤ T := by unfold i; split <;> omega
  have ha₁ : 1 ≤ a j := by
    unfold a; split
    · exact Nat.le_add_right_of_le (Nat.le_add_left _ _)
    · exact Nat.le_add_left _ _
  have hb := ha j
  have hv := (Nat.div_lt_iff_lt_mul hp0).mpr (bounds j).2
  refine ⟨htm, x j % p, x j / p, T-i j, a j-1, by omega, by omega, by omega, by omega, ?_⟩
  have ha₂ := congrArg (fun z : ℕ => z*q) (Nat.sub_add_cancel ha₁)
  have hi₂ := congrArg (fun z : ℕ => z*p^2) (Nat.sub_add_cancel hi)
  have he := (bounds j).1
  unfold C at he

  linear_combination (norm := ring) Nat.mod_add_div (x j) p + he + ha₂ + hi₂

end CubeStudy


namespace CubeStudy
open Finset

/-- No primitive weird number has the form 2^k p^e q with p,q distinct odd primes
and e ≥ 3. There are no upper bounds on the primes or the exponents. -/
theorem no_primitive_weird_single {k e p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) (he : 3 ≤ e) :
    ¬ ((2^k * p^e * q).Weird ∧
      ∀ n ∈ (2^k * p^e * q).properDivisors, ¬ n.Weird) := by
  rintro ⟨hw, hprim⟩
  obtain ⟨M, T, hM, hmp, ht, heq, hc, hn⟩ :=
    bridge hp hq hop hoq hne he hw hprim
  obtain ⟨htm, u, v, w, b, hu, hv, hw', hb, hsum⟩ := fit hp hq hne hmp ht heq hc
  let f (j : ℕ) := if j = 0 then u else if j = 1 then v else if j = 2 then w else T
  have hf (j : ℕ) (_ : j < e) : f j < 2^(k+1) := by
    unfold f
    split_ifs <;> omega
  obtain ⟨s, hs, htotal⟩ := blocks (k := k) (e := e) (b := b)
    hp hq hop hoq hne (by omega) f hf (by omega)
  apply hn s hs
  rw [htotal]
  suffices ha : ∀ r ≥ 3, (∑ j ∈ range r, f j * p^j) + b*q + q =
      T * (∑ j ∈ range r, p^j) + M from ha e he
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    simpa [sum_range_succ, f] using hsum
  | succ r hr ih =>
    have hfr : f r = T := by simp [f, show r ≠ 0 by omega, show r ≠ 1 by omega,
      show r ≠ 2 by omega]
    rw [sum_range_succ, sum_range_succ, hfr, mul_add]
    omega

end CubeStudy


namespace CubeStudy

lemma gridRow {k s M : ℕ} (hs : s.Prime) (hos : Odd s) (hM : M+1=2^(k+1))
    (a b c : ℕ) (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) :
    ∃ u : Finset ℕ, (∀ w ∈ u, w ∣ 2^k * s^2) ∧
      (∑ w ∈ u, w) = a + b*s + c*s^2 := by
  have hf : ∀ i < 2, (if i = 0 then a else b) < 2^(k+1) := by
    intro i _
    split <;> omega
  obtain ⟨u, hu, hsum⟩ := stackedSubset hs hos (fun i => if i = 0 then a else b) hf
  have hs0 := hs.pos
  obtain ⟨v, hv, htot⟩ := scaledSubset (k := k) (m := s^2) (n := c)
    (by positivity) (by omega)
  have huv : Disjoint u v := disjoint_left.mpr fun w hw hw' => (hu w hw).2 (hv w hw').2
  refine ⟨u ∪ v, ?_, ?_⟩
  · intro w hw
    rcases mem_union.mp hw with h | h
    · exact (hu w h).1
    · exact (hv w h).1
  · rw [sum_union huv, hsum, htot]
    simp [sum_range_succ]

lemma gridAppend {t l h : ℕ} (hl0 : 0 < l) (hnot : ¬ l ∣ t)
    {u v : Finset ℕ} (hu : ∀ w ∈ u, w ∣ t) (hv : ∀ w ∈ v, w ∣ t*l^h) :
    ∃ r : Finset ℕ, (∀ w ∈ r, w ∣ t*l^(h+1)) ∧
      (∑ w ∈ r, w) = (∑ w ∈ u, w) + (∑ w ∈ v, w)*l := by
  have huv : Disjoint u (v.image (fun w => w*l)) := by
    refine disjoint_left.mpr ?_
    intro w hw hw'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hw'
    exact hnot ((Nat.dvd_mul_left l x).trans (hu _ hw))
  refine ⟨u ∪ v.image (fun w => w*l), ?_, ?_⟩
  · intro w hw
    rcases mem_union.mp hw with h | h
    · exact (hu w h).trans (Nat.dvd_mul_right _ _)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_dvd_mul_right (hv x hx) l
  · rw [sum_union huv, sum_image, ← sum_mul]
    intro x _ y _ hxy
    exact Nat.mul_right_cancel hl0 hxy

theorem grid {k e f s l M : ℕ} (hs : s.Prime) (hl : l.Prime) (hos : Odd s) (hol : Odd l)
    (hsl : s < l) (hef : (e=3 ∧ f=2) ∨ (e=2 ∧ f=3)) (hM : M+1=2^(k+1))
    (a b c d g i j z : ℕ) (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M)
    (hg : g ≤ M) (hi : i ≤ M) (hj : j ≤ M) (hz : z ≤ M) :
    ∃ u ⊆ (2^k*s^e*l^f).properDivisors,
      (∑ w ∈ u, w) = a + b*s + c*l + d*s^2 + g*(s*l) + i*l^2 + j*(s^2*l) + z*(s*l^2) := by
  have hnot : ¬ l ∣ 2^k*s^2 := by
    intro h
    rcases hl.dvd_mul.mp h with h | h
    · exact odd_not_dvd_two_pow hl hol k h
    · exact hsl.ne ((Nat.prime_dvd_prime_iff_eq hl hs).mp (hl.dvd_of_dvd_pow h)).symm
  obtain ⟨u, hu, hsu⟩ := gridRow hs hos hM a b d ha hb hd
  obtain ⟨v, hv, hsv⟩ := gridRow hs hos hM c g j hc hg hj
  obtain ⟨w, hw, hsw⟩ := gridRow hs hos hM i z 0 hi hz (Nat.zero_le _)
  obtain ⟨r, hr, hsr⟩ := gridAppend (h := 0) (v := w) hl.pos hnot hv (by simpa using hw)
  obtain ⟨t, ht, hst⟩ := gridAppend hl.pos hnot hu hr
  have hs0 := hs.pos
  have hl0 := hl.pos
  have hp : 0 < 2^k*s^2*l^2 := by positivity
  have hdiv : 2^k*s^2*l^2 ∣ 2^k*s^e*l^f ∧ 2^k*s^2*l^2 < 2^k*s^e*l^f := by
    rcases hef with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [show 2^k*s^3*l^2 = 2^k*s^2*l^2*s by ring]
      exact ⟨Nat.dvd_mul_right _ _, lt_mul_of_one_lt_right hp hs.one_lt⟩
    · rw [show 2^k*s^2*l^3 = 2^k*s^2*l^2*l by ring]
      exact ⟨Nat.dvd_mul_right _ _, lt_mul_of_one_lt_right hp hl.one_lt⟩
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    rw [Nat.mem_properDivisors]
    exact ⟨(ht x hx).trans hdiv.1, (Nat.le_of_dvd hp (ht x hx)).trans_lt hdiv.2⟩
  · rw [hst, hsr, hsu, hsv, hsw]
    ring

end CubeStudy

namespace CubeStudy

private lemma width_gap {M d b W R : ℕ}
    (hW0 : 0 < W) (hWd : W ≤ d) (hW : W + d*b = M*(M+1))
    (hd3 : 3 ≤ d) (hdm : d+3 ≤ M+1) (hR : b = d + R) (hev : R % 2 = 0) :
    6 ≤ R ∧ d ≤ (R/4)*R := by
  have hprod : M*M < d*b := by nlinarith only [hW, hWd, hdm]
  have hsum : 2*M < d+b := by
    by_contra! hn
    have h₁ := Nat.mul_le_mul hn hn
    have h₂ : 4*d*b ≤ (d+b)*(d+b) := by
      rw [hR]
      nlinarith only [Nat.zero_le (R*R)]
    nlinarith only [hprod, h₁, h₂]
  have hsum' : 2*(M+1) ≤ d+b := by omega
  have h₁ := Nat.mul_le_mul hsum' (show 2*M ≤ d+b-2 by omega)
  have h₂ : 2*R + 4*d + 4*W ≤ R*R := by
    have heq : (d+b)*(d+b) = R*R + 4*d*b := by rw [hR]; ring
    have hm := congrArg (fun z => (d+b)*z) (show d+b-2+2 = d+b by omega)
    nlinarith only [h₁, heq, hW, hm, hR]
  constructor
  · by_contra! h
    have : R ≤ 4 := by omega
    nlinarith only [h₂, hd3, hW0, Nat.mul_le_mul this this]
  · have h : R ≤ 4*(R/4)+2 := by omega
    nlinarith only [Nat.mul_le_mul_right R h, h₂, hW0]

private lemma width_residues {k B s l d b W : ℕ}
    (hs : s.Prime) (hl : l.Prime) (hsl : s < l) (hB : B = 2^(k+1))
    (hd : d+B = s) (hb : b+B = l) (hod : Odd d) (hd3 : 3 ≤ d) (hdB : d+3 ≤ B)
    (hW0 : 0 < W) (hWd : W ≤ d) (hgap : s+6 ≤ l)
    (hprod : d*l+B+W = B*s) (hdb : W + d*b+B = B*B) :
    4 ≤ l%s ∧ 4 ≤ s-l%s := by
  let u := l%s
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    exact hsl.ne ((Nat.prime_dvd_prime_iff_eq hs hl).mp (Nat.dvd_of_mod_eq_zero he))
  have hult : u < s := Nat.mod_lt _ hs.pos
  have hdvd : s ∣ B+W+d*u := by
    rw [Nat.dvd_add_iff_left (Nat.dvd_mul_right s (d*(l/s)))]
    refine ⟨B, ?_⟩
    have hmod : u + s*(l/s) = l := Nat.mod_add_div _ _
    nlinarith only [hprod, congrArg (fun z => d*z) hmod]
  obtain ⟨m, hm⟩ := hdvd
  have hs0 := hs.pos
  change 4 ≤ u ∧ 4 ≤ s-u
  constructor
  · by_contra! h
    have hls : 2*s < l := by
      by_contra! hn
      have hmod : u + s*(l/s) = l := Nat.mod_add_div _ _
      have hdiv : l/s ≤ 1 := by
        by_contra! h'
        have := Nat.mul_le_mul_left s (show 2 ≤ l/s by omega)
        omega
      have := Nat.mul_le_mul_left s hdiv
      omega
    have hsmall : 2*d < B := by
      by_contra! hn
      nlinarith only [hprod, hW0, Nat.mul_le_mul_left d hls.le,
        Nat.mul_le_mul_right s hn]
    have hgt : s < s*m := by
      have := Nat.mul_le_mul_left d hu
      nlinarith only [this, hm, hW0, hd]
    have hlt : s*m < s*2 := by
      have := Nat.mul_le_mul_left d (show u ≤ 3 by omega)
      nlinarith only [this, hm, hWd, hd, hsmall]
    have hm' := (Nat.mul_lt_mul_left hs0).mp hlt
    have := Nat.mul_le_mul_left s (show m ≤ 1 by omega)
    omega
  · by_contra! h
    let v := s-u
    have hv : u+v = s := by unfold v; omega
    have hvlo : 1 ≤ v := by omega
    have hvhi : v ≤ 3 := by omega
    have hrel : s*m+d*v = B+W+d*s := by
      nlinarith only [hm, congrArg (fun z => d*z) hv]
    have h₁ : s*m < s*(d+1) := by
      nlinarith only [hrel, hWd, hd, hd3, Nat.mul_le_mul_left d hvlo]
    have h₂ : s*d < s*(m+1) := by
      nlinarith only [hrel, hW0, hd, hdB, Nat.mul_le_mul_left d hvhi]
    have hmd : m = d := by
      have := (Nat.mul_lt_mul_left hs0).mp h₁
      have := (Nat.mul_lt_mul_left hs0).mp h₂
      omega
    have hdiv : d ∣ B*B := by
      refine ⟨b+v, ?_⟩
      rw [hmd] at hrel
      nlinarith only [hdb, hrel]
    have hcop : d.Coprime B := by
      rw [hB]
      exact (Nat.coprime_two_right.mpr hod).pow_right _
    have hone := (hcop.pow_right 2).eq_one_of_dvd (by simpa [pow_two] using hdiv)
    omega

private lemma width_near {M s l d W R t : ℕ} (hd : d+(M+1) = s) (hdm : d+3 ≤ M+1)
    (hm8 : 8 ≤ M+1) (hd3 : 3 ≤ d) (hW0 : 0 < W)
    (hprod : d*l+(M+1)+W = (M+1)*s)
    (hR : s+R = l) (hR6 : 6 ≤ R) (hnear : 2*R ≤ s) (ht : 4*t ≤ R) :
    s^2+2*t*l ≤ M*s+M+M*l := by
  have hid : M*s+M+M*l+R+2*d+1 = s^2+s*R+W := by
    rw [← hR, ← hd] at hprod ⊢
    nlinarith only [hprod]
  have hs11 : 11 ≤ s := by omega
  have hds : 2*d+3 ≤ s := by omega
  have h₁ : 8*t*l ≤ 3*R*s := by
    nlinarith only [Nat.mul_le_mul ht (show 2*l ≤ 3*s by omega)]
  have h₂ : 4*R + 8*d ≤ s*R := by
    have h := Nat.mul_le_mul_left (s-4) hR6
    have hm := congrArg (fun z => z*R) (show s-4+4 = s by omega)
    nlinarith only [h, hm, hs11, hds, show s-4+4 = s by omega]
  nlinarith only [hid, h₁, h₂, hW0]

private lemma width_far {M s l d W t : ℕ} (hd : d+(M+1) = s) (hdm : d+3 ≤ M+1)
    (hm8 : 8 ≤ M+1) (hod : Odd d) (hd0 : 0 < d) (hW0 : 0 < W)
    (hprod : d*l+(M+1)+W = (M+1)*s) (hfar : 3*s < 2*l) (ht : 4*t ≤ d+3) :
    s^2+2*t*l ≤ M*s+M+M*l := by
  have hsmall : 3*d < 2*(M+1)-1 := by
    by_contra! h
    have h' : 2*(M+1) ≤ 3*d+1 := by omega
    nlinarith only [hprod, hW0, hd, hdm, Nat.mul_le_mul_right s h',
      Nat.mul_lt_mul_of_pos_left hfar hd0]
  obtain ⟨u, hu⟩ := hod
  have h₁ : 6*t + 2*M ≤ 3*M+4 := by omega
  have h₂ : 3*(d+1) ≤ 2*(M+1) := by omega
  have h₃ : 3*M*s + 4*l ≤ 2*M*l + 6*s := by
    have hm := congrArg (fun z => z*l) (show M-2+2 = M by omega)
    have hn := congrArg (fun z => z*s) (show M-2+2 = M by omega)
    nlinarith only [hm, hn, Nat.mul_le_mul_left (M-2) hfar.le]
  have h₄ : 8*s ≤ M*s+3*M := by
    nlinarith only [Nat.mul_le_mul_right s (show 7 ≤ M by omega),
      show s ≤ 3*M by omega]
  nlinarith only [h₃, h₄, Nat.mul_le_mul_right l h₁, Nat.mul_le_mul_right s h₂,
    congrArg (fun z => z*s) hd]

theorem width {k M s l d b W : ℕ} (hs : s.Prime) (hl : l.Prime) (hos : Odd s)
    (hol : Odd l) (hsl : s < l) (hM : M+1 = 2^(k+1)) (hd : d+(M+1)=s)
    (hb : b+(M+1)=l) (hd0 : 0<d) (hW0 : 0<W) (hWd : W ≤ d)
    (hW : W+d*b=M*(M+1)) (hd3 : 3 ≤ d) (hdm : d+3 ≤ M+1) (hm8 : 8 ≤ M+1) :
    ∃ t : ℕ, t+1 ≤ d ∧ 2*t ≤ M ∧ d ≤ t*(l%s) ∧ d ≤ t*(s-l%s) ∧
      s^2+t*l ≤ M*s+M+(M-t)*l := by
  let R := l-s
  have hR : s+R = l := by unfold R; omega
  have hbR : b = d+R := by omega
  obtain ⟨i, hi⟩ := hos
  obtain ⟨j, hj⟩ := hol
  have hev : R%2 = 0 := by omega
  have hod : Odd d := by
    rw [pow_succ] at hM
    exact ⟨d/2, by omega⟩
  obtain ⟨hR6, hRmul⟩ := width_gap hW0 hWd hW hd3 hdm hbR hev
  have hprod : d*l+(M+1)+W = (M+1)*s := by
    rw [← hb, ← hd]
    nlinarith only [hW]
  have hdb : W+d*b+(M+1) = (M+1)*(M+1) := by nlinarith only [hW]
  obtain ⟨hu, hv⟩ := width_residues hs hl hsl hM hd hb hod hd3 hdm hW0 hWd
    (by omega) hprod hdb
  let r := min (l%s) (s-l%s)
  have hr4 : 4 ≤ r := le_min hu hv
  have hr0 : 0 < r := by omega
  let t := (d-1)/r + 1
  have hceil : ∀ a : ℕ, t ≤ a ↔ d ≤ a*r := by
    intro a
    change (d-1)/r + 1 ≤ a ↔ d ≤ a*r
    rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hr0]
    omega
  have htr : d ≤ t*r := (hceil t).mp le_rfl
  have ht : 4*t ≤ d+3 := by
    have h : t ≤ (d+3)/4 := (hceil _).mpr
      (le_trans (show d ≤ (d+3)/4*4 by omega) (Nat.mul_le_mul_left _ hr4))
    omega
  refine ⟨t, by omega, by omega, htr.trans (Nat.mul_le_mul_left t (min_le_left _ _)),
    htr.trans (Nat.mul_le_mul_left t (min_le_right _ _)), ?_⟩
  have hw : s^2+2*t*l ≤ M*s+M+M*l := by
    by_cases hnear : 2*R ≤ s
    · have huR : l%s = R := by
        rw [Nat.mod_eq_sub_mod hsl.le, Nat.mod_eq_of_lt (by omega : l-s < s)]
      have hrR : r = R := by
        unfold r
        rw [huR, min_eq_left (by omega : R ≤ s-R)]
      have htn : t ≤ R/4 := (hceil _).mpr (by rw [hrR]; exact hRmul)
      exact width_near hd hdm hm8 hd3 hW0 hprod hR hR6 hnear (by omega)
    · exact width_far hd hdm hm8 hod hd0 hW0 hprod (by omega) ht
  have hm := congrArg (fun z => z*l) (Nat.sub_add_cancel (by omega : t ≤ M))
  nlinarith only [hw, hm]

end CubeStudy


namespace CubeStudy

/-- The forbidden interval occupies less than half the residues. The step bounds
force a good residue among any t+1 consecutive terms. -/
lemma good_residue {s l M t d u : ℕ} (hs : 0 < s) (hd : d+(M+1)=s)
    (hdm : d ≤ M) (hr : d ≤ t*(l%s)) (hr' : d ≤ t*(s-l%s)) :
    ∃ j ≤ t, (u+j*l)%s ≤ M := by
  let r := l % s
  let a (j : ℕ) := (u+j*l)%s
  have hr0 : r < s := Nat.mod_lt _ hs
  have halt (j : ℕ) : a j < s := Nat.mod_lt _ hs
  have hstep (j : ℕ) : a (j+1) = a j + r ∨ a (j+1) + s = a j + r := by
    have hh : a (j+1) = (a j + r) % s := by
      unfold a r
      rw [add_mul, one_mul, ← add_assoc, Nat.add_mod (u+j*l) l s]
    rw [hh]
    by_cases h : a j + r < s
    · left; exact Nat.mod_eq_of_lt h
    · right
      have := halt j
      rw [Nat.mod_eq_sub_mod (by omega : s ≤ a j + r),
        Nat.mod_eq_of_lt (show a j + r - s < s by omega)]
      omega
  by_contra! h
  have bad (j : ℕ) (hj : j ≤ t) : M < a j := h j hj
  have h0 := bad 0 (Nat.zero_le _)
  have ht := bad t le_rfl
  have ht' := halt t
  have h0' := halt 0
  by_cases small : r ≤ s-r
  · have ha (j : ℕ) (hj : j ≤ t) : a j = a 0 + j*r := by
      induction j with
      | zero => simp
      | succ j ih =>
        have := ih (by omega)
        have := bad (j+1) hj
        have := halt j
        have := hstep j
        rw [Nat.succ_mul]; omega
    change d ≤ t*r at hr
    have := ha t le_rfl
    omega
  · have ha (j : ℕ) (hj : j ≤ t) : a j + j*(s-r) = a 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have := ih (by omega)
        have := bad j (by omega)
        have := halt (j+1)
        have := hstep j
        rw [Nat.succ_mul]; omega
    change d ≤ t*(s-r) at hr'
    have := ha t le_rfl
    omega

/-- Start at the largest admissible multiple of l, then go back at most t steps. -/
lemma low_window {s l M t d x : ℕ} (hs : 0 < s) (hl : 0 < l) (hd : d+(M+1)=s)
    (hdm : d ≤ M) (ht : t+1 ≤ d) (hr : d ≤ t*(l%s)) (hr' : d ≤ t*(s-l%s))
    (hdl : d*l < (M+1)*s)
    (hlo : t*l ≤ x) (hhi : x ≤ M*s+M+(M-t)*l) :
    ∃ a b c : ℕ, a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ x = a+b*s+c*l := by
  let z := min M (x/l)
  have hz : z ≤ M := min_le_left _ _
  have htz : t ≤ z := le_min (by omega) ((Nat.le_div_iff_mul_le hl).mpr hlo)
  have hzx : z*l ≤ x := (Nat.le_div_iff_mul_le hl).mp (min_le_right _ _)
  obtain ⟨j,hj,hgood⟩ := good_residue (u := x-z*l) hs hd hdm hr hr'
  let v := x-z*l+j*l
  have hvs : v < (M+1)*s := by
    by_cases h : z = M
    · have he : (M-t)*l + t*l = M*l := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have hm := Nat.mul_le_mul_right l hj
      unfold v
      rw [add_mul, one_mul]
      rw [h] at hzx ⊢
      omega
    · have he : z = x/l := min_eq_right (by unfold z at h; omega)
      have hx := Nat.lt_div_mul_add (a := x) hl
      have hm := Nat.mul_le_mul_right l (show j+1 ≤ d by omega)
      rw [add_mul, one_mul] at hm
      unfold v; rw [he]; omega
  have hu := (Nat.div_lt_iff_lt_mul hs).mpr hvs
  refine ⟨v%s, v/s, z-j, hgood, by omega, by omega, ?_⟩
  have hx := Nat.mod_add_div v s
  rw [mul_comm s] at hx
  have hjz : (z-j)*l + j*l = z*l := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
  rw [hx]
  unfold v; omega

end CubeStudy

namespace CubeStudy

lemma peel {M lo hi w x : ℕ} (hw : 0 < w) (hspan : lo+w ≤ hi)
    (hl : lo ≤ x) (hh : x ≤ hi + M*w) :
    ∃ y c : ℕ, lo ≤ y ∧ y ≤ hi ∧ c ≤ M ∧ x = y + c*w := by
  by_cases h : lo+M*w ≤ x
  · exact ⟨x-M*w,M,by omega,by omega,le_rfl,by omega⟩
  · have hu := (Nat.div_lt_iff_lt_mul hw).mpr (show x-lo < M*w by omega)
    have hlow := Nat.div_mul_le_self (x-lo) w
    have hhigh := Nat.lt_div_mul_add (a := x-lo) hw
    exact ⟨x-(x-lo)/w*w,(x-lo)/w,by omega,by omega,hu.le,by omega⟩

lemma grow {M lo hi w v : ℕ} (hspan : lo+w ≤ hi)
    (h : v ≤ (M+1)*w) : lo+v ≤ hi+M*w := by
  rw [add_mul, one_mul] at h
  omega

set_option maxHeartbeats 600000 in
theorem cover {s l M t d x : ℕ} (hs : 0 < s) (hsl : s < l)
    (hd : d+(M+1)=s) (hdm : d+3 ≤ M+1) (ht : t+1 ≤ d)
    (hr : d ≤ t*(l%s)) (hr' : d ≤ t*(s-l%s)) (hdl : d*l < (M+1)*s)
    (hspan : s^2+t*l ≤ M*s+M+(M-t)*l)
    (hlo : t*l ≤ x) (hhi : x ≤ s*l^2) :
    ∃ a b c d' g i j z : ℕ, a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ d' ≤ M ∧ g ≤ M ∧
      i ≤ M ∧ j ≤ M ∧ z ≤ M ∧
      x = a + b*s + c*l + d'*s^2 + g*(s*l) + i*l^2 + j*(s^2*l) + z*(s*l^2) := by
  have hm : 1 ≤ M := by omega
  have hl : 0 < l := by omega
  have hl' : l ≤ (M+1)*s := by
    exact (Nat.le_mul_of_pos_left l (by omega : 0 < d)).trans hdl.le
  let L := t*l
  let H := M*s+M+(M-t)*l
  have h₁ : L + s^2 ≤ H := by unfold L H; omega
  have h₂ : L + s*l ≤ H + M*s^2 := by
    apply grow h₁
    nlinarith only [Nat.mul_le_mul_left s hl']
  have h₃ : L + l^2 ≤ H + M*s^2 + M*(s*l) := by
    apply grow h₂
    nlinarith only [Nat.mul_le_mul_right l hl']
  have h₄ : L + s^2*l ≤ H + M*s^2 + M*(s*l) + M*l^2 := by
    have hle : s ≤ 2*M := by omega
    have hsq : s*l ≤ l^2 := by nlinarith
    have ha := Nat.mul_le_mul_right (s*l) hle
    have hb := Nat.mul_le_mul_left M hsq
    nlinarith only [ha,hb,h₁, Nat.zero_le (M*s^2), Nat.zero_le (s^2)]
  have h₅ : L + s*l^2 ≤ H + M*s^2 + M*(s*l) + M*l^2 + M*(s^2*l) := by
    apply grow h₄
    nlinarith only [Nat.mul_le_mul_left (s*l) hl']
  have hu : x ≤ H + M*s^2 + M*(s*l) + M*l^2 + M*(s^2*l) + M*(s*l^2) := by omega
  obtain ⟨x₅,z,hl₅,hu₅,hz,hx⟩ := peel (by positivity) h₅ hlo hu
  obtain ⟨x₄,j,hl₄,hu₄,hj,hx₅⟩ := peel (by positivity) h₄ hl₅ hu₅
  obtain ⟨x₃,i,hl₃,hu₃,hi,hx₄⟩ := peel (by positivity) h₃ hl₄ hu₄
  obtain ⟨x₂,g,hl₂,hu₂,hg,hx₃⟩ := peel (by positivity) h₂ hl₃ hu₃
  obtain ⟨x₁,f,hl₁,hu₁,hf,hx₂⟩ := peel (by positivity) h₁ hl₂ hu₂
  obtain ⟨a,b,c,ha,hb,hc,hx₁⟩ :=
    low_window hs hl hd (by omega) ht hr hr' hdl hl₁ hu₁
  refine ⟨a,b,c,f,g,i,j,z,ha,hb,hc,hf,hg,hi,hj,hz,?_⟩
  rw [hx,hx₅,hx₄,hx₃,hx₂,hx₁]

end CubeStudy

namespace CubeStudy

theorem no_square_cube {k e f s l : ℕ} (hs : s.Prime) (hl : l.Prime)
    (hos : Odd s) (hol : Odd l) (hsl : s < l)
    (hef : (e=3 ∧ f=2) ∨ (e=2 ∧ f=3)) :
    ¬ ((2^k*s^e*l^f).Weird ∧
      ∀ n ∈ (2^k*s^e*l^f).properDivisors, ¬ n.Weird) := by
  rintro ⟨hw,hprim⟩
  obtain ⟨M,d,b,W,x,hM,hd,hb,hd0,hW0,hWd,hW,hlo,hhi,hno⟩ :=
    cubic_bounds hs hl hos hol hsl hef hw hprim
  obtain ⟨hd3,hdm,hm8⟩ := cubic_dimensions hl hos hol hsl hM hd hb hd0 hW0 hWd hW
  obtain ⟨t,ht,htm,hr,hr',hspan⟩ :=
    width hs hl hos hol hsl hM hd hb hd0 hW0 hWd hW hd3 hdm hm8
  have hdl : d*l < (M+1)*s := by
    rw [← hd, ← hb]
    nlinarith
  have htx : t*l ≤ x := by nlinarith only [hlo,Nat.mul_le_mul_right l htm]
  obtain ⟨a,c,r,f',g,i,j,z,ha,hc,hR,hf,hg,hi,hj,hz,hx⟩ :=
    cover hs.pos hsl hd hdm ht hr hr' hdl hspan htx hhi
  obtain ⟨u,hu,heq⟩ := grid hs hl hos hol hsl hef hM a c r f' g i j z ha hc hR hf hg hi hj hz
  exact hno u hu (heq.trans hx.symm)

/-- Exclusion with at most two distinct odd primes. The second odd prime may
be absent. The first has exponent at least three. -/
theorem no_two_odd {k e f p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) (he : 3 ≤ e) :
    ¬ ((2^k*p^e*q^f).Weird ∧
      ∀ n ∈ (2^k*p^e*q^f).properDivisors, ¬ n.Weird) := by
  by_cases hf0 : f = 0
  · subst f
    rw [pow_zero, mul_one]
    rintro ⟨hw,_⟩
    have hpp : p ∣ p^e := dvd_pow_self _ (by omega)
    have hpl := large_prime (k := k) hp hop hw (Nat.mul_dvd_mul_left _ hpp)
    let M := 2^(k+1)-1
    have hM : M+1 = 2^(k+1) := Nat.sub_add_cancel (show 0 < (2:ℕ)^(k+1) by positivity)
    have hσ := sigma_rectangle (e := e) (f := 0) hp hq hop hoq hne hM
    have hz : geo q 0 = 0 := by simp [geo]
    rw [pow_zero, mul_one, hz, mul_zero, zero_add, mul_one] at hσ
    have hgeo : p * geo p e + 1 = geo p e + p^e := by
      unfold geo
      rw [← geom_sum_succ, sum_range_succ]
    rw [hgeo] at hσ
    have hpos := Nat.abundant_iff_sum_divisors.mp hw.1
    rw [hσ] at hpos
    have hbig := Nat.mul_le_mul_right (geo p e) (show M+1 ≤ p by omega)
    rw [pow_succ] at hM
    nlinarith only [hbig,hgeo,hpos,congrArg (fun t => t*p^e) hM]
  by_cases hf1 : f = 1
  · subst f
    rw [pow_one]
    exact no_primitive_weird_single hp hq hop hoq hne he
  by_cases h : 6 ≤ e+f
  · exact no_primitive_weird_higher hp hq hop hoq hne (by omega) (by omega) h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact no_square_cube hp hq hop hoq hlt (by omega)
  · rw [mul_right_comm (2^k) (p^e) (q^f)]
    exact no_square_cube hq hp hoq hop hgt (by omega)

end CubeStudy

open Finset
namespace CubeStudy

theorem support {p n : ℕ} (hp : p.Prime) (hop : Odd p) (hn : 0 < n)
    (hd : p^3 ∣ n) (hcard : (n.primeFactors.erase 2).card < 3) :
    ∃ k e f q : ℕ, q.Prime ∧ Odd q ∧ p ≠ q ∧ 3 ≤ e ∧ n = 2^k * p^e * q^f := by
  have hp2 : p ≠ 2 := by
    have := Nat.odd_iff.mp hop
    omega
  have hpmem : p ∈ n.primeFactors.erase 2 :=
    mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_pow_self p (by decide : 3 ≠ 0)).trans hd, hn.ne'⟩⟩
  let S := (n.primeFactors.erase 2).erase p
  have hc : S.card ≤ 1 := by
    unfold S
    rw [card_erase_of_mem hpmem]
    omega
  obtain ⟨q, hq, hq2, hpq, hS⟩ :
      ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p ≠ q ∧ ∀ r ∈ S, r = q := by
    by_cases h : S.Nonempty
    · obtain ⟨q, hq⟩ := h
      obtain ⟨hqp, hmem⟩ := mem_erase.mp hq
      obtain ⟨hq2, hmem'⟩ := mem_erase.mp hmem
      exact ⟨q, Nat.prime_of_mem_primeFactors hmem', hq2, hqp.symm,
        fun r hr => card_le_one.mp hc r hr q hq⟩
    · obtain ⟨q, hgt, hq⟩ := Nat.exists_infinite_primes (p+1)
      have := hp.two_le
      exact ⟨q, hq, by omega, by omega, fun r hr => False.elim (h ⟨r, hr⟩)⟩
  have hsubset : n.primeFactors ⊆ ({2,p,q} : Finset ℕ) := by
    intro r hr
    by_cases h2 : r = 2
    · simp [h2]
    by_cases h : r = p
    · simp [h]
    have hrq := hS r (mem_erase.mpr ⟨h, mem_erase.mpr ⟨h2, hr⟩⟩)
    simp [hrq]
  refine ⟨n.factorization 2, n.factorization p, n.factorization q, q, hq,
    hq.odd_of_ne_two hq2, hpq, (hp.pow_dvd_iff_le_factorization hn.ne').mp hd, ?_⟩
  calc
    n = ∏ r ∈ n.primeFactors, r ^ n.factorization r :=
      Nat.prod_primeFactors_pow_factorization hn.ne'
    _ = ∏ r ∈ ({2,p,q} : Finset ℕ), r ^ n.factorization r := by
      refine prod_subset hsubset ?_
      intro r _ hr
      have hzero : n.factorization r = 0 := Finsupp.notMem_support_iff.mp hr
      rw [hzero, pow_zero]
    _ = _ := by
      rw [prod_insert (by simp [hp2.symm, hq2.symm]), prod_insert (by simp [hpq]),
        prod_singleton, mul_assoc]

end CubeStudy

namespace CubeStudy

/-- Any witness to MathOverflow 506281 must have at least three distinct
odd prime divisors, regardless of their sizes or multiplicities. -/
theorem three_odd_primes {p n : ℕ} (hp : p.Prime) (hop : Odd p) (hn : 0 < n)
    (hd : p^3 ∣ n) (hw : n.Weird)
    (hprim : ∀ m ∈ n.properDivisors, ¬ m.Weird) :
    3 ≤ (n.primeFactors.erase 2).card := by
  by_contra! h
  obtain ⟨k,e,f,q,hq,hoq,hne,he,rfl⟩ := support hp hop hn hd h
  exact no_two_odd hp hq hop hoq hne he ⟨hw,hprim⟩

end CubeStudy
#print axioms CubeStudy.three_odd_primes
