import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2

-- Step ComplexityTheory.P_ne_NP.R1.H2.R2.H1: poly-time CNF-SAT verifier FinTM2
-- Credit: @MatthewTomas

/-!
# Polynomial-Time CNF-SAT Verifier (`ComplexityTheory.P_ne_NP.R1.H2.R2.H1`)

Constructs an explicit 7-stack, 12-label `FinTM2` verifying the exact-length 2-bit-stream CNF-SAT
relation from `ComplexityTheory.P_ne_NP.R1.H2.R2` in time `2 * N ^ 2 + 10 * N + 25`.
-/

namespace CookReckhowH1

open ComplexityTheory Computability Turing StateTransition

def evalCNFStep (w : List Bool) (st : Bool × Bool × ℕ × Option Bool) (b : Bool) :
    Bool × Bool × ℕ × Option Bool :=
  match st.2.2.2 with
  | none => (st.1, st.2.1, st.2.2.1, some b)
  | some false =>
    if b then (st.1 && st.2.1, false, 0, none)
    else (st.1, st.2.1, st.2.2.1 + 1, none)
  | some true =>
    (st.1, st.2.1 || (w[st.2.2.1]?.getD false == b), st.2.2.1 + 1, none)

def evalCNF (x w : List Bool) : Bool :=
  (x.foldl (evalCNFStep w) (true, false, 0, none)).1

def satR (p : List Bool × List Bool) : Bool :=
  decide (p.2.length = p.1.length + 1) && evalCNF p.1 p.2

abbrev kInp : Fin 7 := 0
abbrev kOut : Fin 7 := 1
abbrev kXRev : Fin 7 := 2
abbrev kWRev : Fin 7 := 3
abbrev kXStk : Fin 7 := 4
abbrev kWStk : Fin 7 := 5
abbrev kWLeft : Fin 7 := 6

abbrev lParseX : Fin 12 := 0
abbrev lParseW : Fin 12 := 1
abbrev lCheckFirstW : Fin 12 := 2
abbrev lCheckLen : Fin 12 := 3
abbrev lEvalPair : Fin 12 := 4
abbrev lRewindW : Fin 12 := 5
abbrev lDrainXRev : Fin 12 := 6
abbrev lDrainWRev : Fin 12 := 7
abbrev lDrainXStk : Fin 12 := 8
abbrev lDrainWStk : Fin 12 := 9
abbrev lDrainWLeft : Fin 12 := 10
abbrev lFinish : Fin 12 := 11

abbrev SatState := Bool × Bool × Option Bool × Option Bool

def satInitState : SatState := (true, false, none, none)

abbrev satTM : FinTM2 where
  K := Fin 7
  k₀ := kInp
  k₁ := kOut
  Γ _ := Bool
  Λ := Fin 12
  main := lParseX
  σ := SatState
  initialState := satInitState
  m := fun l =>
    match l with
    | ⟨0, _⟩ =>
      .pop kInp (fun s o => (s.1, s.2.1, o, none))
        (.branch (fun s => s.2.2.1.getD false)
          (.pop kInp (fun s _ => s)
            (.pop kInp (fun s _ => s)
              (.pop kInp (fun s o => (s.1, s.2.1, o, none))
                (.pop kInp (fun s _ => s)
                  (.pop kInp (fun s _ => s)
                    (.push kXRev (fun s => s.2.2.1.getD false)
                      (.load (fun s => (s.1, s.2.1, none, none))
                        (.goto (fun _ => lParseX)))))))))
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lParseW))))
    | ⟨1, _⟩ =>
      .pop kInp (fun s o => (s.1, s.2.1, o, none))
        (.branch (fun s => s.2.2.1.isSome)
          (.pop kInp (fun s o => (s.1, s.2.1, o, none))
            (.pop kInp (fun s _ => s)
              (.push kWRev (fun s => s.2.2.1.getD false)
                (.load (fun s => (s.1, s.2.1, none, none))
                  (.goto (fun _ => lParseW))))))
          (.load (fun _ => (true, false, none, none)) (.goto (fun _ => lCheckFirstW))))
    | ⟨2, _⟩ =>
      .pop kWRev (fun s o => (s.1, s.2.1, o, none))
        (.branch (fun s => s.2.2.1.isSome)
          (.push kWStk (fun s => s.2.2.1.getD false)
            (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lCheckLen))))
          (.load (fun _ => (false, false, none, none)) (.goto (fun _ => lDrainXRev))))
    | ⟨3, _⟩ =>
      .pop kXRev (fun s o => (s.1, s.2.1, o, none))
        (.pop kWRev (fun s o => (s.1, s.2.1, s.2.2.1, o))
          (.branch (fun s => s.2.2.1.isSome)
            (.branch (fun s => s.2.2.2.isSome)
              (.push kXStk (fun s => s.2.2.1.getD false)
                (.push kWStk (fun s => s.2.2.2.getD false)
                  (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lCheckLen)))))
              (.load (fun _ => (false, false, none, none)) (.goto (fun _ => lDrainXRev))))
            (.branch (fun s => s.2.2.2.isSome)
              (.load (fun _ => (false, false, none, none)) (.goto (fun _ => lDrainXRev)))
              (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lEvalPair))))))
    | ⟨4, _⟩ =>
      .pop kXStk (fun s o => (s.1, s.2.1, o, none))
        (.branch (fun s => s.2.2.1.isSome)
          (.pop kXStk (fun s o => (s.1, s.2.1, s.2.2.1, o))
            (.branch (fun s => s.2.2.2.isSome)
              (.branch (fun s => s.2.2.1.getD false)
                (.pop kWStk (fun s o =>
                  (s.1, s.2.1 || (o.getD false == s.2.2.2.getD false), o, none))
                  (.branch (fun s => s.2.2.1.isSome)
                    (.push kWLeft (fun s => s.2.2.1.getD false)
                      (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lEvalPair))))
                    (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lEvalPair)))))
                (.branch (fun s => s.2.2.2.getD false)
                  (.load (fun s => (s.1 && s.2.1, false, none, none)) (.goto (fun _ => lRewindW)))
                  (.pop kWStk (fun s o => (s.1, s.2.1, o, none))
                    (.branch (fun s => s.2.2.1.isSome)
                      (.push kWLeft (fun s => s.2.2.1.getD false)
                        (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lEvalPair))))
                      (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lEvalPair)))))))
              (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lDrainXRev)))))
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lDrainXRev))))
    | ⟨5, _⟩ =>
      .pop kWLeft (fun s o => (s.1, s.2.1, o, none))
        (.branch (fun s => s.2.2.1.isSome)
          (.push kWStk (fun s => s.2.2.1.getD false)
            (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lRewindW))))
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lEvalPair))))
    | ⟨6, _⟩ =>
      .pop kXRev (fun s o => (s.1, s.2.1, o, none))
        (.branch (fun s => s.2.2.1.isSome)
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lDrainXRev)))
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lDrainWRev))))
    | ⟨7, _⟩ =>
      .pop kWRev (fun s o => (s.1, s.2.1, o, none))
        (.branch (fun s => s.2.2.1.isSome)
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lDrainWRev)))
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lDrainXStk))))
    | ⟨8, _⟩ =>
      .pop kXStk (fun s o => (s.1, s.2.1, o, none))
        (.branch (fun s => s.2.2.1.isSome)
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lDrainXStk)))
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lDrainWStk))))
    | ⟨9, _⟩ =>
      .pop kWStk (fun s o => (s.1, s.2.1, o, none))
        (.branch (fun s => s.2.2.1.isSome)
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lDrainWStk)))
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lDrainWLeft))))
    | ⟨10, _⟩ =>
      .pop kWLeft (fun s o => (s.1, s.2.1, o, none))
        (.branch (fun s => s.2.2.1.isSome)
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lDrainWLeft)))
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => lFinish))))
    | ⟨11, _⟩ =>
      .push kOut (fun s => s.1)
        (.load (fun _ => satInitState) .halt)

def mkStk (inp out xRev wRev xStk wStk wLeft : List Bool) : Fin 7 → List Bool
  | ⟨0, _⟩ => inp
  | ⟨1, _⟩ => out
  | ⟨2, _⟩ => xRev
  | ⟨3, _⟩ => wRev
  | ⟨4, _⟩ => xStk
  | ⟨5, _⟩ => wStk
  | ⟨6, _⟩ => wLeft

def evals_one {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩

def evals_cast {α : Type*} {f : α → Option α} {a b₁ b₂ : α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a (some b₁) m₁) (hb : b₁ = b₂) (hm : m₁ ≤ m₂) :
    EvalsToInTime f a (some b₂) m₂ :=
  ⟨⟨h.steps, by rw [← hb]; exact h.evals_in_steps⟩, le_trans h.steps_le_m hm⟩

lemma mkStk_upd_0 (a b c d e f g v : List Bool) :
    Function.update (mkStk a b c d e f g) kInp v = mkStk v b c d e f g := by
  funext i; fin_cases i <;> rfl

lemma mkStk_upd_1 (a b c d e f g v : List Bool) :
    Function.update (mkStk a b c d e f g) kOut v = mkStk a v c d e f g := by
  funext i; fin_cases i <;> rfl

lemma mkStk_upd_2 (a b c d e f g v : List Bool) :
    Function.update (mkStk a b c d e f g) kXRev v = mkStk a b v d e f g := by
  funext i; fin_cases i <;> rfl

lemma mkStk_upd_3 (a b c d e f g v : List Bool) :
    Function.update (mkStk a b c d e f g) kWRev v = mkStk a b c v e f g := by
  funext i; fin_cases i <;> rfl

lemma mkStk_upd_4 (a b c d e f g v : List Bool) :
    Function.update (mkStk a b c d e f g) kXStk v = mkStk a b c d v f g := by
  funext i; fin_cases i <;> rfl

lemma mkStk_upd_5 (a b c d e f g v : List Bool) :
    Function.update (mkStk a b c d e f g) kWStk v = mkStk a b c d e v g := by
  funext i; fin_cases i <;> rfl

lemma mkStk_upd_6 (a b c d e f g v : List Bool) :
    Function.update (mkStk a b c d e f g) kWLeft v = mkStk a b c d e f v := by
  funext i; fin_cases i <;> rfl

lemma satTM_step_some (l : Fin 12) (v : SatState) (S : Fin 7 → List Bool) :
    satTM.step ⟨some l, v, S⟩ = some (TM2.stepAux (satTM.m l) v S) :=
  rfl

lemma bitEncode_list_nil : BitstringEncoding.bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    BitstringEncoding.bitEncode (b :: l) = true :: b :: false :: BitstringEncoding.bitEncode l := rfl

lemma delimit_bitEncode_nil :
    BitstringEncoding.delimit (BitstringEncoding.bitEncode ([] : List Bool)) = [false] := rfl

lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    BitstringEncoding.delimit (BitstringEncoding.bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false ::
        BitstringEncoding.delimit (BitstringEncoding.bitEncode l) := rfl

lemma bitEncode_list_length (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_list_cons]
    simp [ih]
    omega

lemma bitEncode_pair_length (x w : List Bool) :
    (BitstringEncoding.bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
    BitstringEncoding.bitEncode w).length = _
  rw [List.length_append, BitstringEncoding.length_delimit, bitEncode_list_length,
    bitEncode_list_length]
  omega

def evals_parseX (x rest xRev : List Bool) :
    EvalsToInTime satTM.step
      ⟨some lParseX, satInitState,
        mkStk (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++ rest)
          [] xRev [] [] [] []⟩
      (some ⟨some lParseW, satInitState,
        mkStk rest [] (x.reverse ++ xRev) [] [] [] []⟩)
      (x.length + 1) := by
  induction x generalizing xRev with
  | nil =>
    apply evals_one
    rw [delimit_bitEncode_nil, satTM_step_some]
    dsimp only [satTM, lParseX, TM2.stepAux, satInitState, mkStk]
    rw [mkStk_upd_0]
    rfl
  | cons b bs ih =>
    have hstep :
        satTM.step
          ⟨some lParseX, satInitState,
            mkStk (BitstringEncoding.delimit (BitstringEncoding.bitEncode (b :: bs)) ++ rest)
              [] xRev [] [] [] []⟩ =
        some ⟨some lParseX, satInitState,
          mkStk (BitstringEncoding.delimit (BitstringEncoding.bitEncode bs) ++ rest)
            [] (b :: xRev) [] [] [] []⟩ := by
      rw [delimit_bitEncode_cons, satTM_step_some]
      dsimp only [satTM, lParseX, TM2.stepAux, satInitState, mkStk]
      rw [mkStk_upd_0, mkStk_upd_0, mkStk_upd_0, mkStk_upd_0, mkStk_upd_0, mkStk_upd_0,
        mkStk_upd_2]
      rfl
    have h2 := ih (b :: xRev)
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) h2
    exact evals_cast htr
      (by simp only [List.reverse_cons, List.append_assoc]; rfl)
      (by simp only [List.length_cons]; omega)

def evals_parseW (w xRev wRev : List Bool) :
    EvalsToInTime satTM.step
      ⟨some lParseW, satInitState,
        mkStk (BitstringEncoding.bitEncode w) [] xRev wRev [] [] []⟩
      (some ⟨some lCheckFirstW, satInitState,
        mkStk [] [] xRev (w.reverse ++ wRev) [] [] []⟩)
      (w.length + 1) := by
  induction w generalizing wRev with
  | nil =>
    apply evals_one
    rw [bitEncode_list_nil, satTM_step_some]
    dsimp only [satTM, lParseW, TM2.stepAux, satInitState, mkStk]
    rw [mkStk_upd_0]
    rfl
  | cons b bs ih =>
    have hstep :
        satTM.step
          ⟨some lParseW, satInitState,
            mkStk (BitstringEncoding.bitEncode (b :: bs)) [] xRev wRev [] [] []⟩ =
        some ⟨some lParseW, satInitState,
          mkStk (BitstringEncoding.bitEncode bs) [] xRev (b :: wRev) [] [] []⟩ := by
      rw [bitEncode_list_cons, satTM_step_some]
      dsimp only [satTM, lParseW, TM2.stepAux, satInitState, mkStk]
      rw [mkStk_upd_0, mkStk_upd_0, mkStk_upd_0, mkStk_upd_3]
      rfl
    have h2 := ih (b :: wRev)
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) h2
    exact evals_cast htr
      (by simp only [List.reverse_cons, List.append_assoc]; rfl)
      (by simp only [List.length_cons]; omega)

def evals_drainXRev (allSat cSat : Bool) (xRev wRev xStk wStk wLeft : List Bool) :
    EvalsToInTime satTM.step
      ⟨some lDrainXRev, (allSat, cSat, none, none), mkStk [] [] xRev wRev xStk wStk wLeft⟩
      (some ⟨some lDrainWRev, (allSat, cSat, none, none), mkStk [] [] [] wRev xStk wStk wLeft⟩)
      (xRev.length + 1) := by
  induction xRev with
  | nil =>
    apply evals_one
    rw [satTM_step_some]
    dsimp only [satTM, lDrainXRev, TM2.stepAux, mkStk]
    rw [mkStk_upd_2]
    rfl
  | cons b bs ih =>
    have hstep :
        satTM.step ⟨some lDrainXRev, (allSat, cSat, none, none),
          mkStk [] [] (b :: bs) wRev xStk wStk wLeft⟩ =
        some ⟨some lDrainXRev, (allSat, cSat, none, none),
          mkStk [] [] bs wRev xStk wStk wLeft⟩ := by
      rw [satTM_step_some]
      dsimp only [satTM, lDrainXRev, TM2.stepAux, mkStk]
      rw [mkStk_upd_2]
      rfl
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) ih
    exact evals_cast htr rfl (by simp only [List.length_cons]; omega)

def evals_drainWRev (allSat cSat : Bool) (wRev xStk wStk wLeft : List Bool) :
    EvalsToInTime satTM.step
      ⟨some lDrainWRev, (allSat, cSat, none, none), mkStk [] [] [] wRev xStk wStk wLeft⟩
      (some ⟨some lDrainXStk, (allSat, cSat, none, none), mkStk [] [] [] [] xStk wStk wLeft⟩)
      (wRev.length + 1) := by
  induction wRev with
  | nil =>
    apply evals_one
    rw [satTM_step_some]
    dsimp only [satTM, lDrainWRev, TM2.stepAux, mkStk]
    rw [mkStk_upd_3]
    rfl
  | cons b bs ih =>
    have hstep :
        satTM.step ⟨some lDrainWRev, (allSat, cSat, none, none),
          mkStk [] [] [] (b :: bs) xStk wStk wLeft⟩ =
        some ⟨some lDrainWRev, (allSat, cSat, none, none),
          mkStk [] [] [] bs xStk wStk wLeft⟩ := by
      rw [satTM_step_some]
      dsimp only [satTM, lDrainWRev, TM2.stepAux, mkStk]
      rw [mkStk_upd_3]
      rfl
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) ih
    exact evals_cast htr rfl (by simp only [List.length_cons]; omega)

def evals_drainXStk (allSat cSat : Bool) (xStk wStk wLeft : List Bool) :
    EvalsToInTime satTM.step
      ⟨some lDrainXStk, (allSat, cSat, none, none), mkStk [] [] [] [] xStk wStk wLeft⟩
      (some ⟨some lDrainWStk, (allSat, cSat, none, none), mkStk [] [] [] [] [] wStk wLeft⟩)
      (xStk.length + 1) := by
  induction xStk with
  | nil =>
    apply evals_one
    rw [satTM_step_some]
    dsimp only [satTM, lDrainXStk, TM2.stepAux, mkStk]
    rw [mkStk_upd_4]
    rfl
  | cons b bs ih =>
    have hstep :
        satTM.step ⟨some lDrainXStk, (allSat, cSat, none, none),
          mkStk [] [] [] [] (b :: bs) wStk wLeft⟩ =
        some ⟨some lDrainXStk, (allSat, cSat, none, none),
          mkStk [] [] [] [] bs wStk wLeft⟩ := by
      rw [satTM_step_some]
      dsimp only [satTM, lDrainXStk, TM2.stepAux, mkStk]
      rw [mkStk_upd_4]
      rfl
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) ih
    exact evals_cast htr rfl (by simp only [List.length_cons]; omega)

def evals_drainWStk (allSat cSat : Bool) (wStk wLeft : List Bool) :
    EvalsToInTime satTM.step
      ⟨some lDrainWStk, (allSat, cSat, none, none), mkStk [] [] [] [] [] wStk wLeft⟩
      (some ⟨some lDrainWLeft, (allSat, cSat, none, none), mkStk [] [] [] [] [] [] wLeft⟩)
      (wStk.length + 1) := by
  induction wStk with
  | nil =>
    apply evals_one
    rw [satTM_step_some]
    dsimp only [satTM, lDrainWStk, TM2.stepAux, mkStk]
    rw [mkStk_upd_5]
    rfl
  | cons b bs ih =>
    have hstep :
        satTM.step ⟨some lDrainWStk, (allSat, cSat, none, none),
          mkStk [] [] [] [] [] (b :: bs) wLeft⟩ =
        some ⟨some lDrainWStk, (allSat, cSat, none, none),
          mkStk [] [] [] [] [] bs wLeft⟩ := by
      rw [satTM_step_some]
      dsimp only [satTM, lDrainWStk, TM2.stepAux, mkStk]
      rw [mkStk_upd_5]
      rfl
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) ih
    exact evals_cast htr rfl (by simp only [List.length_cons]; omega)

def evals_drainWLeft (allSat cSat : Bool) (wLeft : List Bool) :
    EvalsToInTime satTM.step
      ⟨some lDrainWLeft, (allSat, cSat, none, none), mkStk [] [] [] [] [] [] wLeft⟩
      (some ⟨some lFinish, (allSat, cSat, none, none), mkStk [] [] [] [] [] [] []⟩)
      (wLeft.length + 1) := by
  induction wLeft with
  | nil =>
    apply evals_one
    rw [satTM_step_some]
    dsimp only [satTM, lDrainWLeft, TM2.stepAux, mkStk]
    rw [mkStk_upd_6]
    rfl
  | cons b bs ih =>
    have hstep :
        satTM.step ⟨some lDrainWLeft, (allSat, cSat, none, none),
          mkStk [] [] [] [] [] [] (b :: bs)⟩ =
        some ⟨some lDrainWLeft, (allSat, cSat, none, none),
          mkStk [] [] [] [] [] [] bs⟩ := by
      rw [satTM_step_some]
      dsimp only [satTM, lDrainWLeft, TM2.stepAux, mkStk]
      rw [mkStk_upd_6]
      rfl
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) ih
    exact evals_cast htr rfl (by simp only [List.length_cons]; omega)

def evals_finish (allSat cSat : Bool) :
    EvalsToInTime satTM.step
      ⟨some lFinish, (allSat, cSat, none, none), mkStk [] [] [] [] [] [] []⟩
      (some ⟨none, satInitState, mkStk [] [allSat] [] [] [] [] []⟩)
      1 := by
  apply evals_one
  rw [satTM_step_some]
  dsimp only [satTM, lFinish, TM2.stepAux, satInitState, mkStk]
  rw [mkStk_upd_1]
  rfl

def evals_drainAll (allSat cSat : Bool) (xRev wRev xStk wStk wLeft : List Bool) :
    EvalsToInTime satTM.step
      ⟨some lDrainXRev, (allSat, cSat, none, none), mkStk [] [] xRev wRev xStk wStk wLeft⟩
      (some ⟨none, satInitState, mkStk [] [allSat] [] [] [] [] []⟩)
      (xRev.length + wRev.length + xStk.length + wStk.length + wLeft.length + 6) := by
  have h1 := evals_drainXRev allSat cSat xRev wRev xStk wStk wLeft
  have h2 := evals_drainWRev allSat cSat wRev xStk wStk wLeft
  have h3 := evals_drainXStk allSat cSat xStk wStk wLeft
  have h4 := evals_drainWStk allSat cSat wStk wLeft
  have h5 := evals_drainWLeft allSat cSat wLeft
  have h6 := evals_finish allSat cSat
  have ha := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
  have hb := EvalsToInTime.trans _ _ _ _ _ _ ha h3
  have hc := EvalsToInTime.trans _ _ _ _ _ _ hb h4
  have hd := EvalsToInTime.trans _ _ _ _ _ _ hc h5
  have he := EvalsToInTime.trans _ _ _ _ _ _ hd h6
  exact evals_cast he rfl (by omega)

def evals_rewindW (allSat cSat : Bool) (xStk wStk wLeft : List Bool) :
    EvalsToInTime satTM.step
      ⟨some lRewindW, (allSat, cSat, none, none), mkStk [] [] [] [] xStk wStk wLeft⟩
      (some ⟨some lEvalPair, (allSat, cSat, none, none),
        mkStk [] [] [] [] xStk (wLeft.reverse ++ wStk) []⟩)
      (wLeft.length + 1) := by
  induction wLeft generalizing wStk with
  | nil =>
    apply evals_one
    rw [satTM_step_some]
    dsimp only [satTM, lRewindW, TM2.stepAux, mkStk]
    rw [mkStk_upd_6]
    rfl
  | cons b bs ih =>
    have hstep :
        satTM.step ⟨some lRewindW, (allSat, cSat, none, none),
          mkStk [] [] [] [] xStk wStk (b :: bs)⟩ =
        some ⟨some lRewindW, (allSat, cSat, none, none),
          mkStk [] [] [] [] xStk (b :: wStk) bs⟩ := by
      rw [satTM_step_some]
      dsimp only [satTM, lRewindW, TM2.stepAux, mkStk]
      rw [mkStk_upd_6, mkStk_upd_5]
      rfl
    have h2 := ih (b :: wStk)
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) h2
    exact evals_cast htr
      (by simp only [List.reverse_cons, List.append_assoc]; rfl)
      (by simp only [List.length_cons]; omega)

def evals_checkLen_eq (xRev wRev xStk wStk : List Bool) (hlen : xRev.length = wRev.length) :
    EvalsToInTime satTM.step
      ⟨some lCheckLen, satInitState, mkStk [] [] xRev wRev xStk wStk []⟩
      (some ⟨some lEvalPair, satInitState,
        mkStk [] [] [] [] (xRev.reverse ++ xStk) (wRev.reverse ++ wStk) []⟩)
      (xRev.length + 1) := by
  induction xRev generalizing wRev xStk wStk with
  | nil =>
    cases wRev with
    | nil =>
      apply evals_one
      rw [satTM_step_some]
      dsimp only [satTM, lCheckLen, TM2.stepAux, satInitState, mkStk]
      rw [mkStk_upd_2, mkStk_upd_3]
      rfl
    | cons _ _ => simp at hlen
  | cons bx xs ih =>
    cases wRev with
    | nil => simp at hlen
    | cons bw ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hstep :
          satTM.step ⟨some lCheckLen, satInitState,
            mkStk [] [] (bx :: xs) (bw :: ws) xStk wStk []⟩ =
          some ⟨some lCheckLen, satInitState,
            mkStk [] [] xs ws (bx :: xStk) (bw :: wStk) []⟩ := by
        rw [satTM_step_some]
        dsimp only [satTM, lCheckLen, TM2.stepAux, satInitState, mkStk]
        rw [mkStk_upd_2, mkStk_upd_3, mkStk_upd_4, mkStk_upd_5]
        rfl
      have h2 := ih ws (bx :: xStk) (bw :: wStk) hlen
      have htr := EvalsToInTime.trans _ 1 (xs.length + 1) _ _ _ (evals_one hstep) h2
      exact evals_cast htr
        (by simp only [List.reverse_cons, List.append_assoc]; rfl)
        (by simp only [List.length_cons]; omega)

def evals_checkLen_ne (xRev wRev xStk wStk : List Bool) (hne : xRev.length ≠ wRev.length) :
    EvalsToInTime satTM.step
      ⟨some lCheckLen, satInitState, mkStk [] [] xRev wRev xStk wStk []⟩
      (some ⟨none, satInitState, mkStk [] [false] [] [] [] [] []⟩)
      (2 * xRev.length + wRev.length + xStk.length + wStk.length + 8) := by
  induction xRev generalizing wRev xStk wStk with
  | nil =>
    cases wRev with
    | nil => exact absurd rfl hne
    | cons bw ws =>
      have hstep :
          satTM.step ⟨some lCheckLen, satInitState,
            mkStk [] [] [] (bw :: ws) xStk wStk []⟩ =
          some ⟨some lDrainXRev, (false, false, none, none),
            mkStk [] [] [] ws xStk wStk []⟩ := by
        rw [satTM_step_some]
        dsimp only [satTM, lCheckLen, TM2.stepAux, satInitState, mkStk]
        rw [mkStk_upd_2, mkStk_upd_3]
        rfl
      have hd := evals_drainAll false false [] ws xStk wStk []
      have htr := EvalsToInTime.trans _ 1 _ _ _ _ (evals_one hstep) hd
      exact evals_cast htr rfl (by simp only [List.length_nil, List.length_cons]; omega)
  | cons bx xs ih =>
    cases wRev with
    | nil =>
      have hstep :
          satTM.step ⟨some lCheckLen, satInitState,
            mkStk [] [] (bx :: xs) [] xStk wStk []⟩ =
          some ⟨some lDrainXRev, (false, false, none, none),
            mkStk [] [] xs [] xStk wStk []⟩ := by
        rw [satTM_step_some]
        dsimp only [satTM, lCheckLen, TM2.stepAux, satInitState, mkStk]
        rw [mkStk_upd_2, mkStk_upd_3]
        rfl
      have hd := evals_drainAll false false xs [] xStk wStk []
      have htr := EvalsToInTime.trans _ 1 _ _ _ _ (evals_one hstep) hd
      exact evals_cast htr rfl (by simp only [List.length_nil, List.length_cons]; omega)
    | cons bw ws =>
      have hne' : xs.length ≠ ws.length := by
        intro h
        apply hne
        simp [h]
      have hstep :
          satTM.step ⟨some lCheckLen, satInitState,
            mkStk [] [] (bx :: xs) (bw :: ws) xStk wStk []⟩ =
          some ⟨some lCheckLen, satInitState,
            mkStk [] [] xs ws (bx :: xStk) (bw :: wStk) []⟩ := by
        rw [satTM_step_some]
        dsimp only [satTM, lCheckLen, TM2.stepAux, satInitState, mkStk]
        rw [mkStk_upd_2, mkStk_upd_3, mkStk_upd_4, mkStk_upd_5]
        rfl
      have h2 := ih ws (bx :: xStk) (bw :: wStk) hne'
      have htr := EvalsToInTime.trans _ 1 _ _ _ _ (evals_one hstep) h2
      exact evals_cast htr rfl (by simp only [List.length_cons]; omega)

lemma head?_eq_getElem?_of_split {w wLeft wStk : List Bool} {idx : ℕ}
    (hsplit : wLeft.reverse ++ wStk = w) (hlen : wLeft.length = min idx w.length) :
    wStk.head? = w[idx]? := by
  have hdrop : w.drop idx = wStk := by
    rw [← hsplit, List.drop_append]
    have hrevlen : wLeft.reverse.length = min idx w.length := by
      rw [List.length_reverse, hlen]
    by_cases hle : idx ≤ w.length
    · have h1 : wLeft.reverse.length = idx := by rw [hrevlen]; exact min_eq_left hle
      rw [List.drop_eq_nil_of_le (by omega), List.nil_append, h1, Nat.sub_self, List.drop_zero]
    · have h1 : wLeft.reverse.length = w.length := by rw [hrevlen]; exact min_eq_right (by omega)
      have hstk : wStk = [] := by
        have htot : wLeft.reverse.length + wStk.length = w.length := by
          rw [← List.length_append, hsplit]
        have : wStk.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      subst hstk
      rw [List.drop_eq_nil_of_le (by omega), List.drop_nil, List.nil_append]
  rw [← hdrop]
  cases h : w.drop idx with
  | nil =>
    have hle : w.length ≤ idx := List.drop_eq_nil_iff.mp h
    simp [List.getElem?_eq_none hle]
  | cons v rest =>
    have hlt : idx < w.length := by
      by_contra hge
      have hle : w.length ≤ idx := Nat.le_of_not_lt hge
      rw [List.drop_eq_nil_of_le hle] at h
      cases h
    have hcons := List.drop_eq_getElem_cons hlt
    rw [h] at hcons
    injection hcons with hv _
    simp [List.getElem?_eq_getElem hlt, hv]

structure EvalPairRes (w : List Bool) (n : ℕ) (xStk wStk wLeft : List Bool)
    (allSat cSat : Bool) (idx : ℕ) where
  cSat' : Bool
  wStk' : List Bool
  wLeft' : List Bool
  htot : wLeft'.length + wStk'.length = w.length
  heval : EvalsToInTime satTM.step
    ⟨some lEvalPair, (allSat, cSat, none, none), mkStk [] [] [] [] xStk wStk wLeft⟩
    (some ⟨some lDrainXRev,
      ((xStk.foldl (evalCNFStep w) (allSat, cSat, idx, none)).1, cSat', none, none),
      mkStk [] [] [] [] [] wStk' wLeft'⟩)
    ((n + 1) * (w.length + 2))

def evals_evalPair (w : List Bool) :
    ∀ n : ℕ, ∀ xStk wStk wLeft : List Bool, ∀ allSat cSat : Bool, ∀ idx : ℕ,
      xStk.length ≤ n →
      wLeft.reverse ++ wStk = w →
      wLeft.length = min idx w.length →
      EvalPairRes w n xStk wStk wLeft allSat cSat idx := by
  intro n
  induction n with
  | zero =>
    intro xStk wStk wLeft allSat cSat idx hx hsplit hlen
    have hnil : xStk = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)
    subst hnil
    have htot : wLeft.length + wStk.length = w.length := by
      have := congrArg List.length hsplit
      simpa using this
    have hstep :
        satTM.step ⟨some lEvalPair, (allSat, cSat, none, none),
          mkStk [] [] [] [] [] wStk wLeft⟩ =
        some ⟨some lDrainXRev, (allSat, cSat, none, none),
          mkStk [] [] [] [] [] wStk wLeft⟩ := by
      rw [satTM_step_some]
      dsimp only [satTM, lEvalPair, TM2.stepAux, mkStk]
      rw [mkStk_upd_4]
      rfl
    exact ⟨cSat, wStk, wLeft, htot, evals_cast (evals_one hstep) rfl (by omega)⟩
  | succ m ih =>
    intro xStk wStk wLeft allSat cSat idx hx hsplit hlen
    have htot : wLeft.length + wStk.length = w.length := by
      have := congrArg List.length hsplit
      simpa using this
    cases xStk with
    | nil =>
      have hstep :
          satTM.step ⟨some lEvalPair, (allSat, cSat, none, none),
            mkStk [] [] [] [] [] wStk wLeft⟩ =
          some ⟨some lDrainXRev, (allSat, cSat, none, none),
            mkStk [] [] [] [] [] wStk wLeft⟩ := by
        rw [satTM_step_some]
        dsimp only [satTM, lEvalPair, TM2.stepAux, mkStk]
        rw [mkStk_upd_4]
        rfl
      exact ⟨cSat, wStk, wLeft, htot, evals_cast (evals_one hstep) rfl (by nlinarith)⟩
    | cons a rest1 =>
      cases rest1 with
      | nil =>
        have hstep :
            satTM.step ⟨some lEvalPair, (allSat, cSat, none, none),
              mkStk [] [] [] [] [a] wStk wLeft⟩ =
            some ⟨some lDrainXRev, (allSat, cSat, none, none),
              mkStk [] [] [] [] [] wStk wLeft⟩ := by
          rw [satTM_step_some]
          dsimp only [satTM, lEvalPair, TM2.stepAux, mkStk]
          rw [mkStk_upd_4, mkStk_upd_4]
          rfl
        exact ⟨cSat, wStk, wLeft, htot,
          evals_cast (evals_one hstep) (by simp [evalCNFStep]; rfl) (by nlinarith)⟩
      | cons b rest =>
        have hrest_le : rest.length ≤ m := by
          simp only [List.length_cons] at hx
          omega
        have hhead := head?_eq_getElem?_of_split hsplit hlen
        cases a
        · cases b
          · -- a = false, b = false: skip variable
            cases wStk with
            | nil =>
              have hstep :
                  satTM.step ⟨some lEvalPair, (allSat, cSat, none, none),
                    mkStk [] [] [] [] (false :: false :: rest) [] wLeft⟩ =
                  some ⟨some lEvalPair, (allSat, cSat, none, none),
                    mkStk [] [] [] [] rest [] wLeft⟩ := by
                rw [satTM_step_some]
                dsimp only [satTM, lEvalPair, TM2.stepAux, mkStk]
                rw [mkStk_upd_4, mkStk_upd_4, mkStk_upd_5]
                rfl
              have hlen' : wLeft.length = min (idx + 1) w.length := by
                simp only [List.length_nil, Nat.add_zero] at htot
                omega
              have r := ih rest [] wLeft allSat cSat (idx + 1) hrest_le hsplit hlen'
              have htr := EvalsToInTime.trans _ 1 _ _ _ _ (evals_one hstep) r.heval
              exact ⟨r.cSat', r.wStk', r.wLeft', r.htot,
                evals_cast htr (by simp [evalCNFStep]; rfl) (by nlinarith)⟩
            | cons v wRest =>
              have hstep :
                  satTM.step ⟨some lEvalPair, (allSat, cSat, none, none),
                    mkStk [] [] [] [] (false :: false :: rest) (v :: wRest) wLeft⟩ =
                  some ⟨some lEvalPair, (allSat, cSat, none, none),
                    mkStk [] [] [] [] rest wRest (v :: wLeft)⟩ := by
                rw [satTM_step_some]
                dsimp only [satTM, lEvalPair, TM2.stepAux, mkStk]
                rw [mkStk_upd_4, mkStk_upd_4, mkStk_upd_5, mkStk_upd_6]
                rfl
              have hsplit' : (v :: wLeft).reverse ++ wRest = w := by
                simpa [List.reverse_cons, List.append_assoc] using hsplit
              have hlen' : (v :: wLeft).length = min (idx + 1) w.length := by
                simp only [List.length_cons] at htot ⊢
                omega
              have r := ih rest wRest (v :: wLeft) allSat cSat (idx + 1) hrest_le hsplit' hlen'
              have htr := EvalsToInTime.trans _ 1 _ _ _ _ (evals_one hstep) r.heval
              exact ⟨r.cSat', r.wStk', r.wLeft', r.htot,
                evals_cast htr (by simp [evalCNFStep]; rfl) (by nlinarith)⟩
          · -- a = false, b = true: close clause & rewind
            have hstep :
                satTM.step ⟨some lEvalPair, (allSat, cSat, none, none),
                  mkStk [] [] [] [] (false :: true :: rest) wStk wLeft⟩ =
                some ⟨some lRewindW, (allSat && cSat, false, none, none),
                  mkStk [] [] [] [] rest wStk wLeft⟩ := by
              rw [satTM_step_some]
              dsimp only [satTM, lEvalPair, TM2.stepAux, mkStk]
              rw [mkStk_upd_4, mkStk_upd_4]
              rfl
            have hrew := evals_rewindW (allSat && cSat) false rest wStk wLeft
            rw [hsplit] at hrew
            have r := ih rest w [] (allSat && cSat) false 0 hrest_le (by simp) (by simp)
            have h12 := EvalsToInTime.trans _ 1 (wLeft.length + 1) _ _ _ (evals_one hstep) hrew
            have htr := EvalsToInTime.trans _ _ _ _ _ _ h12 r.heval
            have hwle : wLeft.length ≤ w.length := by omega
            exact ⟨r.cSat', r.wStk', r.wLeft', r.htot,
              evals_cast htr (by simp [evalCNFStep]; rfl) (by nlinarith)⟩
        · -- a = true, b = val: literal check
          cases wStk with
          | nil =>
            have hstep :
                satTM.step ⟨some lEvalPair, (allSat, cSat, none, none),
                  mkStk [] [] [] [] (true :: b :: rest) [] wLeft⟩ =
                some ⟨some lEvalPair, (allSat, cSat || (false == b), none, none),
                  mkStk [] [] [] [] rest [] wLeft⟩ := by
              rw [satTM_step_some]
              dsimp only [satTM, lEvalPair, TM2.stepAux, mkStk]
              rw [mkStk_upd_4, mkStk_upd_4, mkStk_upd_5]
              rfl
            have hlen' : wLeft.length = min (idx + 1) w.length := by
              simp only [List.length_nil, Nat.add_zero] at htot
              omega
            have hget : w[idx]?.getD false = false := by
              rw [← hhead]; rfl
            have r := ih rest [] wLeft allSat (cSat || (false == b)) (idx + 1)
              hrest_le hsplit hlen'
            have htr := EvalsToInTime.trans _ 1 _ _ _ _ (evals_one hstep) r.heval
            exact ⟨r.cSat', r.wStk', r.wLeft', r.htot,
              evals_cast htr (by simp [evalCNFStep, hget]; rfl) (by nlinarith)⟩
          | cons v wRest =>
            have hstep :
                satTM.step ⟨some lEvalPair, (allSat, cSat, none, none),
                  mkStk [] [] [] [] (true :: b :: rest) (v :: wRest) wLeft⟩ =
                some ⟨some lEvalPair, (allSat, cSat || (v == b), none, none),
                  mkStk [] [] [] [] rest wRest (v :: wLeft)⟩ := by
              rw [satTM_step_some]
              dsimp only [satTM, lEvalPair, TM2.stepAux, mkStk]
              rw [mkStk_upd_4, mkStk_upd_4, mkStk_upd_5, mkStk_upd_6]
              rfl
            have hsplit' : (v :: wLeft).reverse ++ wRest = w := by
              simpa [List.reverse_cons, List.append_assoc] using hsplit
            have hlen' : (v :: wLeft).length = min (idx + 1) w.length := by
              simp only [List.length_cons] at htot ⊢
              omega
            have hget : w[idx]?.getD false = v := by
              rw [← hhead]; rfl
            have r := ih rest wRest (v :: wLeft) allSat (cSat || (v == b)) (idx + 1)
              hrest_le hsplit' hlen'
            have htr := EvalsToInTime.trans _ 1 _ _ _ _ (evals_one hstep) r.heval
            exact ⟨r.cSat', r.wStk', r.wLeft', r.htot,
              evals_cast htr (by simp [evalCNFStep, hget]; rfl) (by nlinarith)⟩

lemma initList_satTM (s : List Bool) :
    initList satTM s = ⟨some lParseX, satInitState, mkStk s [] [] [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext i
  fin_cases i
  · rfl
  · simp [satTM, mkStk, kInp]
  · simp [satTM, mkStk, kInp]
  · simp [satTM, mkStk, kInp]
  · simp [satTM, mkStk, kInp]
  · simp [satTM, mkStk, kInp]
  · simp [satTM, mkStk, kInp]

lemma haltList_satTM (s : List Bool) :
    haltList satTM s = ⟨none, satInitState, mkStk [] s [] [] [] [] []⟩ := by
  unfold haltList
  congr 1
  funext i
  fin_cases i
  · simp [satTM, mkStk, kOut]
  · rfl
  · simp [satTM, mkStk, kOut]
  · simp [satTM, mkStk, kOut]
  · simp [satTM, mkStk, kOut]
  · simp [satTM, mkStk, kOut]
  · simp [satTM, mkStk, kOut]

theorem satR_isPolyTime : IsPolyTime satR := by
  refine ⟨{
    tm := satTM
    inputAlphabet := Equiv.cast rfl
    outputAlphabet := Equiv.cast rfl
    time := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 10 * Polynomial.X + Polynomial.C 25
    outputsFun := fun p => by
      rcases p with ⟨x, w⟩
      set N := (BitstringEncoding.bitEncode (x, w)).length
      have hN : N = 6 * x.length + 3 * w.length + 1 := bitEncode_pair_length x w
      have hpoly :
          (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 10 * Polynomial.X +
            Polynomial.C 25).eval N = 2 * N ^ 2 + 10 * N + 25 := by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      change EvalsToInTime satTM.step
        (initList satTM (List.map id (BitstringEncoding.bitEncode (x, w))))
        (some (haltList satTM (List.map id [satR (x, w)])))
        ((Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 10 * Polynomial.X +
          Polynomial.C 25).eval N)
      rw [List.map_id, List.map_id, initList_satTM, haltList_satTM]
      have hpx := evals_parseX x (BitstringEncoding.bitEncode w) []
      simp only [List.append_nil] at hpx
      have hpw := evals_parseW w x.reverse []
      simp only [List.append_nil] at hpw
      have hp12 := EvalsToInTime.trans _ _ _ _ _ _ hpx hpw
      cases hwrev : w.reverse with
      | nil =>
        have hwnil : w = [] := by
          have := congrArg List.reverse hwrev
          simpa using this
        subst hwnil
        have hsatF : satR (x, []) = false := by
          simp [satR]
        have hstepCF :
            satTM.step ⟨some lCheckFirstW, satInitState, mkStk [] [] x.reverse [] [] [] []⟩ =
            some ⟨some lDrainXRev, (false, false, none, none),
              mkStk [] [] x.reverse [] [] [] []⟩ := by
          rw [satTM_step_some]
          dsimp only [satTM, lCheckFirstW, TM2.stepAux, satInitState, mkStk]
          rw [mkStk_upd_3]
          rfl
        have hd := evals_drainAll false false x.reverse [] [] [] []
        have h1 := EvalsToInTime.trans _ _ _ _ _ _ hp12 (evals_one hstepCF)
        have hfin := EvalsToInTime.trans _ _ _ _ _ _ h1 hd
        exact evals_cast hfin (by simp [hsatF]; rfl) (by
          rw [hpoly]
          simp only [List.length_reverse, List.length_nil] at hN ⊢
          nlinarith)
      | cons bw wTail =>
        rw [hwrev] at hp12
        have hstepCF :
            satTM.step ⟨some lCheckFirstW, satInitState,
              mkStk [] [] x.reverse (bw :: wTail) [] [] []⟩ =
            some ⟨some lCheckLen, satInitState,
              mkStk [] [] x.reverse wTail [] [bw] []⟩ := by
          rw [satTM_step_some]
          dsimp only [satTM, lCheckFirstW, TM2.stepAux, satInitState, mkStk]
          rw [mkStk_upd_3, mkStk_upd_5]
          rfl
        have hp123 := EvalsToInTime.trans _ _ _ _ _ _ hp12 (evals_one hstepCF)
        have hwlen : w.length = wTail.length + 1 := by
          have := congrArg List.length hwrev
          simp only [List.length_reverse, List.length_cons] at this
          exact this
        have hweq : wTail.reverse ++ [bw] = w := by
          have := congrArg List.reverse hwrev
          simpa [List.reverse_cons] using this.symm
        by_cases hlen : x.length = wTail.length
        · have hlen_rev : x.reverse.length = wTail.length := by simpa using hlen
          have hlen_w : w.length = x.length + 1 := by omega
          have hsatT : satR (x, w) = evalCNF x w := by
            simp [satR, hlen_w]
          have hcl := evals_checkLen_eq x.reverse wTail [] [bw] hlen_rev
          simp only [List.reverse_reverse, List.append_nil, hweq, List.length_reverse] at hcl
          have r := evals_evalPair w x.length x w [] true false 0 le_rfl (by simp) (by simp)
          have hd := evals_drainAll (evalCNF x w) r.cSat' [] [] [] r.wStk' r.wLeft'
          have h1 := EvalsToInTime.trans _ _ _ _ _ _ hp123 hcl
          have h2 := EvalsToInTime.trans _ _ _ _ _ _ h1 r.heval
          have hfin := EvalsToInTime.trans _ _ _ _ _ _ h2 hd
          exact evals_cast hfin (by simp [hsatT]; rfl) (by
            rw [hpoly]
            have htot' := r.htot
            simp only [List.length_nil] at htot' ⊢
            nlinarith)
        · have hne_rev : x.reverse.length ≠ wTail.length := by simpa using hlen
          have hne_w : w.length ≠ x.length + 1 := by omega
          have hsatF : satR (x, w) = false := by
            simp [satR, hne_w]
          have hcl := evals_checkLen_ne x.reverse wTail [] [bw] hne_rev
          have hfin := EvalsToInTime.trans _ _ _ _ _ _ hp123 hcl
          exact evals_cast hfin (by simp [hsatF]; rfl) (by
            rw [hpoly]
            simp only [List.length_reverse, List.length_nil, List.length_singleton]
            nlinarith)
  }⟩

end CookReckhowH1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.H1 :=
  CookReckhowH1.satR_isPolyTime
