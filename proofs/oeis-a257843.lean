import OMAStatements.S_oeis_a257843

-- Problem: A257843 (89 is a term of OEIS A257843)
-- Upstream: formal-conjectures statements/oeis-a257843.lean:0 (declaration OMA.S_oeis_a257843.main)
-- Credit: @MatthewTomas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.OeisA257843Proof

open OMA.S_oeis_a257843

private def checkPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkPow2 f d lo && checkPow2 f d (lo + 2 ^ d)

private lemma checkPow2_sound (f : ℕ → Bool) :
    ∀ d lo x, checkPow2 f d lo = true → lo ≤ x → x < lo + 2 ^ d → f x = true
  | 0, lo, x, h, h1, h2 => by rwa [show x = lo by omega]
  | d + 1, lo, x, h, h1, h2 => by
    simp only [checkPow2, Bool.and_eq_true] at h
    by_cases hx : x < lo + 2 ^ d
    · exact checkPow2_sound f d lo x h.1 h1 hx
    · exact checkPow2_sound f d (lo + 2 ^ d) x h.2 (by omega) (by rw [pow_succ] at h2; omega)

private def checkB (a b : ℕ) : Bool :=
  let d := (4 * a - 89) * b - 89 * a
  if d = 0 then true
  else if (89 * a * b) % d ≠ 0 then true
  else decide ((89 * a * b) / d ≤ 108936)

private def checkA (a : ℕ) : Bool :=
  let lo := 89 * a / (4 * a - 89) + 1
  let hi := 178 * a / (4 * a - 89)
  checkPow2 (fun b => if b ≤ hi then checkB a b else true) 10 lo

private def checkAll : Bool :=
  checkPow2 (fun a => if a ≤ 66 then checkA a else true) 6 23

private lemma checkAll_eq_true : checkAll = true := by decide

private lemma sol_nat_eq {a b c : ℕ} (h : Sol 89 a b c) :
    4 * a * b * c = 89 * (b * c + a * c + a * b) := by
  obtain ⟨ha, hab, hbc, hq⟩ := h
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have hq' : (4 : ℚ) * a * b * c = 89 * (b * c + a * c + a * b) := by
    field_simp at hq
    rw [hq]
    ring
  exact_mod_cast hq'

private lemma sol_bounds {a b c : ℕ} (h : Sol 89 a b c) :
    23 ≤ a ∧ a ≤ 66 ∧
    89 * a < (4 * a - 89) * b ∧
    (4 * a - 89) * b < 178 * a ∧
    ((4 * a - 89) * b - 89 * a) * c = 89 * a * b := by
  have heq := sol_nat_eq h
  obtain ⟨ha, hab, hbc, _⟩ := h
  have hbc_pos : 0 < b * c := Nat.mul_pos (by omega) (by omega)
  have ha_ge : 23 ≤ a := by
    have h1 : 89 * (b * c) < 4 * a * (b * c) := by nlinarith
    have h2 : 89 < 4 * a := Nat.lt_of_mul_lt_mul_right h1
    omega
  have ha_le : a ≤ 66 := by
    have h1 : a * c < b * c := Nat.mul_lt_mul_of_pos_right hab (by omega)
    have h2 : a * b < b * c := by nlinarith
    have h3 : 4 * a * (b * c) < 267 * (b * c) := by nlinarith
    have h4 : 4 * a < 267 := Nat.lt_of_mul_lt_mul_right h3
    omega
  have h4a : 89 < 4 * a := by omega
  have hmul : (4 * a - 89) * b * c = 89 * a * c + 89 * a * b := by
    zify [le_of_lt h4a]
    zify at heq
    linarith
  have hlt1 : 89 * a < (4 * a - 89) * b := by
    have h1 : 89 * a * c < (4 * a - 89) * b * c := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right h1
  have hdiv_eq : ((4 * a - 89) * b - 89 * a) * c = 89 * a * b := by
    zify [le_of_lt h4a, le_of_lt hlt1]
    zify [le_of_lt h4a] at hmul
    linarith
  have hlt2 : (4 * a - 89) * b < 178 * a := by
    have hd_pos : 0 < (4 * a - 89) * b - 89 * a := by omega
    have h1 : ((4 * a - 89) * b - 89 * a) * b < 89 * a * b := by
      calc ((4 * a - 89) * b - 89 * a) * b
          < ((4 * a - 89) * b - 89 * a) * c := Nat.mul_lt_mul_of_pos_left hbc hd_pos
        _ = 89 * a * b := hdiv_eq
    have h2 : (4 * a - 89) * b - 89 * a < 89 * a := Nat.lt_of_mul_lt_mul_right h1
    omega
  exact ⟨ha_ge, ha_le, hlt1, hlt2, hdiv_eq⟩

private lemma sol_c_le {a b c : ℕ} (h : Sol 89 a b c) : c ≤ 108936 := by
  obtain ⟨ha_ge, ha_le, hlt1, hlt2, hdiv_eq⟩ := sol_bounds h
  have h4a_pos : 0 < 4 * a - 89 := by omega
  have hlo : 89 * a / (4 * a - 89) + 1 ≤ b := by
    have h1 : 89 * a / (4 * a - 89) < b := by
      rw [Nat.div_lt_iff_lt_mul h4a_pos]
      simpa [mul_comm] using hlt1
    omega
  have hhi : b ≤ 178 * a / (4 * a - 89) := by
    rw [Nat.le_div_iff_mul_le h4a_pos]
    have : b * (4 * a - 89) = (4 * a - 89) * b := mul_comm _ _
    omega
  have hA' := checkPow2_sound (fun a => if a ≤ 66 then checkA a else true) 6 23 a
    checkAll_eq_true ha_ge (by omega)
  have hA : checkA a = true := by simpa [ha_le] using hA'
  have hspan : 178 * a / (4 * a - 89) < 89 * a / (4 * a - 89) + 1 + 2 ^ 10 := by
    have h1 : 89 * a < 1024 * (4 * a - 89) := by omega
    have h2 : 89 * a / (4 * a - 89) < 1024 := (Nat.div_lt_iff_lt_mul h4a_pos).mpr h1
    have h3 : 178 * a / (4 * a - 89) ≤ 2 * (89 * a / (4 * a - 89)) + 1 := by
      have hdiv := Nat.div_add_mod (89 * a) (4 * a - 89)
      have hmod := Nat.mod_lt (89 * a) h4a_pos
      have hle : 178 * a < (2 * (89 * a / (4 * a - 89)) + 2) * (4 * a - 89) := by nlinarith
      have hlt := (Nat.div_lt_iff_lt_mul h4a_pos).mpr hle
      omega
    omega
  have hB' := checkPow2_sound
    (fun b => if b ≤ 178 * a / (4 * a - 89) then checkB a b else true)
    10 (89 * a / (4 * a - 89) + 1) b hA hlo (by omega)
  have hB : checkB a b = true := by simpa [hhi] using hB'
  set d := (4 * a - 89) * b - 89 * a
  have hd_pos : 0 < d := by omega
  have hd_ne : d ≠ 0 := by omega
  have hmod : (89 * a * b) % d = 0 := by
    rw [← hdiv_eq, Nat.mul_mod_right]
  have hquot : (89 * a * b) / d = c := by
    rw [← hdiv_eq, Nat.mul_div_cancel_left c hd_pos]
  simp only [checkB, show (4 * a - 89) * b - 89 * a = d from rfl,
    hd_ne, ↓reduceIte, hmod, ne_eq, not_true_eq_false, hquot, decide_eq_true_eq] at hB
  exact hB

private lemma sol_lex_le {a b c : ℕ} (h : Sol 89 a b c) : LexLE 23 690 61410 a b c := by
  obtain ⟨ha_ge, _, hlt1, _, hdiv_eq⟩ := sol_bounds h
  rcases eq_or_lt_of_le ha_ge with rfl | ha_gt
  · right
    refine ⟨rfl, ?_⟩
    have hb_ge : 683 ≤ b := by omega
    by_cases hb_lt : b < 690
    · exfalso
      have hmul : (3 * b - 2047) * c = 2047 * b := by
        simpa using hdiv_eq
      interval_cases b <;> omega
    · rcases eq_or_lt_of_le (show 690 ≤ b by omega) with rfl | hb_gt
      · right
        refine ⟨rfl, ?_⟩
        have hc : c = 61410 := by omega
        omega
      · exact Or.inl hb_gt
  · exact Or.inl ha_gt

private lemma sol_lex_witness : Sol 89 23 690 61410 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma sol_max_witness : Sol 89 24 306 108936 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end OMA.OeisA257843Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a257843.main := by
  have h1 : OMA.S_oeis_a257843.Sol 89 23 690 61410 ∧
      ∀ a b c, OMA.S_oeis_a257843.Sol 89 a b c → OMA.S_oeis_a257843.LexLE 23 690 61410 a b c :=
    ⟨OMA.OeisA257843Proof.sol_lex_witness, fun _ _ _ h => OMA.OeisA257843Proof.sol_lex_le h⟩
  have h2 : OMA.S_oeis_a257843.Sol 89 24 306 108936 ∧
      ∀ a b c, OMA.S_oeis_a257843.Sol 89 a b c → c ≤ 108936 :=
    ⟨OMA.OeisA257843Proof.sol_max_witness, fun _ _ _ h => OMA.OeisA257843Proof.sol_c_le h⟩
  exact ⟨h1, h2, ⟨23, 690, 61410, 24, 306, 108936, h1, h2, by decide⟩⟩
