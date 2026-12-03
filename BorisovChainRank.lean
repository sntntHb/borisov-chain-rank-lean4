/-
Copyright (c) 2026 Keito Takeyama
Released under the MIT license.

Negative resolution of Borisov's Problem 3.11 (The Lyapin's Notebook, Section 3,
arXiv:2604.04763 / Unsolved Science FORM-21599):
  "Is it true that the chain rank of any finitely generated (or finitely presented)
   semigroup without idempotents is finite?"

We construct the explicit 3-generator, 4-relation finitely presented semigroup
  S = <a, t, s | s t a = a, s t t = t, s a = s, a t = t>
via confluent canonical normal forms (t^p a^q u, where p, q : Nat,
u in {s, st}*, and p + q + |u| > 0), prove associativity, 3-generation,
the exact universal property of the finite presentation, idempotent-freeness
(for all x in S, x * x != x), and an infinite strictly descending chain
  a_0 > a_1 > a_2 > ...   where a_k = t^k a s^k,
thereby refuting Borisov's Problem 3.11 unconditionally in pure Lean 4.36.0 core.
-/

namespace BorisovChainRank

/-- Three semigroup generators `a`, `t`, `s`. -/
inductive Gen : Type where
  | a : Gen
  | t : Gen
  | s : Gen
  deriving DecidableEq, Repr

/-- Tail tokens in the canonical normal form: `s` or `st`. -/
inductive Tok : Type where
  | s : Tok
  | st : Tok
  deriving DecidableEq, Repr

/-- Canonical normal form `t^p a^q u` (`u ∈ {s, st}*`, nonempty). -/
structure NF : Type where
  tCount : Nat
  aCount : Nat
  tail : List Tok
  nonempty : tCount + aCount + tail.length > 0
  deriving DecidableEq, Repr

@[ext]
theorem NF.ext {x y : NF} (ht : x.tCount = y.tCount) (ha : x.aCount = y.aCount)
    (hu : x.tail = y.tail) : x = y := by
  cases x; cases y
  simp only at ht ha hu
  subst ht; subst ha; subst hu
  rfl

/-- Generators `a`, `t`, `s` as normal forms. -/
def genA : NF := ⟨0, 1, [], by simp⟩
def genT : NF := ⟨1, 0, [], by simp⟩
def genS : NF := ⟨0, 0, [Tok.s], by simp⟩

/-- Left multiplication by `t`. -/
def actT (x : NF) : NF :=
  ⟨x.tCount + 1, x.aCount, x.tail, by omega⟩

/-- Left multiplication by `a` (`at -> t`). -/
def actA (x : NF) : NF :=
  match x.tCount with
  | 0 => ⟨0, x.aCount + 1, x.tail, by omega⟩
  | n + 1 => ⟨n + 1, x.aCount, x.tail, by omega⟩

/-- Left multiplication by `st` (`sta -> a`, `stt -> t`). -/
def actST (x : NF) : NF :=
  if x.tCount = 0 ∧ x.aCount = 0 then ⟨0, 0, Tok.st :: x.tail, by simp⟩ else x

/-- Left multiplication by `s` (`sta -> a`, `stt -> t`, `sa -> s`). -/
def actS (x : NF) : NF :=
  match x.tCount with
  | 0 => ⟨0, 0, Tok.s :: x.tail, by simp⟩
  | 1 =>
    match x.aCount with
    | 0 => ⟨0, 0, Tok.st :: x.tail, by simp⟩
    | k + 1 => ⟨0, k + 1, x.tail, by omega⟩
  | n + 2 => ⟨n + 1, x.aCount, x.tail, by omega⟩

def actTok : Tok → NF → NF
  | Tok.s, x => actS x
  | Tok.st, x => actST x

def actTail : List Tok → NF → NF
  | [], x => x
  | tok :: u, x => actTok tok (actTail u x)

def actAPow : Nat → NF → NF
  | 0, x => x
  | n + 1, x => actA (actAPow n x)

def actTPow : Nat → NF → NF
  | 0, x => x
  | n + 1, x => actT (actTPow n x)

/-- Canonical multiplication on `NF`. -/
def mul (x y : NF) : NF :=
  actTPow x.tCount (actAPow x.aCount (actTail x.tail y))

/-! ## Elementary action identities and associativity -/

theorem actA_actT (x : NF) : actA (actT x) = actT x := rfl

theorem actST_of_pos {x : NF} (h : 0 < x.tCount ∨ 0 < x.aCount) : actST x = x := by
  unfold actST
  split
  · next hc => omega
  · rfl

theorem actST_zero {x : NF} (ht : x.tCount = 0) (ha : x.aCount = 0) :
    actST x = ⟨0, 0, Tok.st :: x.tail, by simp⟩ := by
  unfold actST
  split
  · rfl
  · next hc => exfalso; exact hc ⟨ht, ha⟩

theorem actST_actT (x : NF) : actST (actT x) = actT x :=
  actST_of_pos (Or.inl (by simp [actT]))

theorem actST_actA (x : NF) : actST (actA x) = actA x := by
  rcases x with ⟨p, q, u, h⟩
  cases p with
  | zero => exact actST_of_pos (Or.inr (by simp [actA]))
  | succ p' => exact actST_of_pos (Or.inl (by simp [actA]))

theorem actS_actT (x : NF) : actS (actT x) = actST x := by
  rcases x with ⟨p, q, u, h⟩
  cases p with
  | zero =>
    cases q with
    | zero =>
      rw [actST_zero rfl rfl]
      rfl
    | succ q' =>
      rw [actST_of_pos (Or.inr (Nat.succ_pos q'))]
      rfl
  | succ p' =>
    rw [actST_of_pos (Or.inl (Nat.succ_pos p'))]
    rfl

theorem actS_actT_actA (x : NF) : actS (actT (actA x)) = actA x := by
  rw [actS_actT, actST_actA]

theorem actS_actT_actT (x : NF) : actS (actT (actT x)) = actT x := rfl

theorem actS_actA (x : NF) : actS (actA x) = actS x := by
  rcases x with ⟨p, q, u, h⟩
  cases p <;> cases q <;> rfl

theorem actS_actAPow (q : Nat) (x : NF) : actS (actAPow q x) = actS x := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [actAPow, actS_actA, ih]

theorem actTPow_tCount (n : Nat) (x : NF) :
    (actTPow n x).tCount = x.tCount + n := by
  induction n with
  | zero => simp [actTPow]
  | succ n ih => simp [actTPow, actT, ih]; omega

theorem actTPow_aCount (n : Nat) (x : NF) :
    (actTPow n x).aCount = x.aCount := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [actTPow, actT] using ih

theorem actTPow_tail (n : Nat) (x : NF) :
    (actTPow n x).tail = x.tail := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [actTPow, actT] using ih

theorem actAPow_zero_tCount {n : Nat} {x : NF} (ht : x.tCount = 0) :
    actAPow n x = ⟨0, x.aCount + n, x.tail, by have := x.nonempty; omega⟩ := by
  induction n with
  | zero =>
    apply NF.ext <;> simp [actAPow, ht]
  | succ n ih =>
    simp only [actAPow, ih]
    apply NF.ext <;> simp [actA]; omega

theorem actAPow_pos_tCount (n : Nat) {x : NF} (ht : 0 < x.tCount) :
    actAPow n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [actAPow, ih]
    rcases x with ⟨p, q, u, h⟩
    cases p with
    | zero => contradiction
    | succ p' => rfl

theorem actA_of_pos_tCount {x : NF} (ht : 0 < x.tCount) : actA x = x := by
  rcases x with ⟨p, q, u, h⟩
  cases p with
  | zero => contradiction
  | succ p' => rfl

theorem actT_mul (y z : NF) : actT (mul y z) = mul (actT y) z := rfl

theorem actA_mul (y z : NF) : actA (mul y z) = mul (actA y) z := by
  rcases y with ⟨p, q, u, hy⟩
  cases p with
  | zero => rfl
  | succ p' =>
    have ht : 0 < (mul ⟨p' + 1, q, u, hy⟩ z).tCount := by
      simp only [mul, actTPow_tCount]
      omega
    rw [actA_of_pos_tCount ht]
    rfl

theorem actST_mul (y z : NF) : actST (mul y z) = mul (actST y) z := by
  rcases y with ⟨p, q, u, hy⟩
  cases p with
  | zero =>
    cases q with
    | zero =>
      have hst : actST ⟨0, 0, u, hy⟩ = ⟨0, 0, Tok.st :: u, by simp⟩ := actST_zero rfl rfl
      rw [hst]
      rfl
    | succ q' =>
      have hst : actST ⟨0, q' + 1, u, hy⟩ = ⟨0, q' + 1, u, hy⟩ :=
        actST_of_pos (Or.inr (Nat.succ_pos q'))
      rw [hst]
      have hpos : 0 < (mul ⟨0, q' + 1, u, hy⟩ z).tCount ∨
                  0 < (mul ⟨0, q' + 1, u, hy⟩ z).aCount := by
        simp only [mul, actTPow]
        rcases htail : actTail u z with ⟨tp, tq, tu, th⟩
        cases tp with
        | zero =>
          right
          rw [actAPow_zero_tCount (x := ⟨0, tq, tu, th⟩) rfl]
          simp; omega
        | succ tp' =>
          left
          rw [actAPow_pos_tCount (q' + 1) (x := ⟨tp' + 1, tq, tu, th⟩) (Nat.succ_pos tp')]
          exact Nat.succ_pos tp'
      exact actST_of_pos hpos
  | succ p' =>
    have hst : actST ⟨p' + 1, q, u, hy⟩ = ⟨p' + 1, q, u, hy⟩ :=
      actST_of_pos (Or.inl (Nat.succ_pos p'))
    rw [hst]
    have hpos : 0 < (mul ⟨p' + 1, q, u, hy⟩ z).tCount ∨
                0 < (mul ⟨p' + 1, q, u, hy⟩ z).aCount := by
      left
      simp only [mul, actTPow_tCount]
      omega
    exact actST_of_pos hpos

theorem actS_mul (y z : NF) : actS (mul y z) = mul (actS y) z := by
  rcases y with ⟨p, q, u, hy⟩
  cases p with
  | zero =>
    change actS (actAPow q (actTail u z)) = actS (actTail u z)
    exact actS_actAPow q (actTail u z)
  | succ p' =>
    cases p' with
    | zero =>
      cases q with
      | zero =>
        change actS (actT (actTail u z)) = actST (actTail u z)
        exact actS_actT (actTail u z)
      | succ q' =>
        change actS (actT (actA (actAPow q' (actTail u z)))) =
               actA (actAPow q' (actTail u z))
        exact actS_actT_actA (actAPow q' (actTail u z))
    | succ p'' =>
      change actS (actT (actT (actTPow p'' (actAPow q (actTail u z))))) =
             actT (actTPow p'' (actAPow q (actTail u z)))
      exact actS_actT_actT _

theorem actTok_mul (tok : Tok) (y z : NF) :
    actTok tok (mul y z) = mul (actTok tok y) z := by
  cases tok with
  | s => exact actS_mul y z
  | st => exact actST_mul y z

theorem actTail_mul (u : List Tok) (y z : NF) :
    actTail u (mul y z) = mul (actTail u y) z := by
  induction u with
  | nil => rfl
  | cons tok u ih =>
    simp only [actTail, ih, actTok_mul]

theorem actAPow_mul (n : Nat) (y z : NF) :
    actAPow n (mul y z) = mul (actAPow n y) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [actAPow, ih, actA_mul]

theorem actTPow_mul (n : Nat) (y z : NF) :
    actTPow n (mul y z) = mul (actTPow n y) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [actTPow, ih, actT_mul]

/-- Multiplication on canonical normal forms is associative. -/
theorem mul_assoc (x y z : NF) : mul (mul x y) z = mul x (mul y z) := by
  have h : mul x (mul y z) = mul (mul x y) z := by
    change actTPow x.tCount (actAPow x.aCount (actTail x.tail (mul y z))) = mul (mul x y) z
    rw [actTail_mul, actAPow_mul, actTPow_mul]
    rfl
  exact h.symm

/-- The 4 defining relations `sta = a`, `stt = t`, `sa = s`, `at = t` hold in `NF`. -/
theorem rel_sta : mul (mul genS genT) genA = genA := by decide
theorem rel_stt : mul (mul genS genT) genT = genT := by decide
theorem rel_sa  : mul genS genA = genS := by decide
theorem rel_at  : mul genA genT = genT := by decide

/-! ## Generation by `{a, t, s}` -/

def actGen : Gen → NF → NF
  | Gen.a, x => actA x
  | Gen.t, x => actT x
  | Gen.s, x => actS x

def genToNF : Gen → NF
  | Gen.a => genA
  | Gen.t => genT
  | Gen.s => genS

theorem actGen_eq_mul (g : Gen) (x : NF) : actGen g x = mul (genToNF g) x := by
  cases g <;> rfl

def evalWordAux : Gen → List Gen → NF
  | g, [] => genToNF g
  | g, h :: rest => actGen g (evalWordAux h rest)

def evalList : List Gen → Option NF
  | [] => none
  | g :: gs => some (evalWordAux g gs)

def tokToGens : Tok → List Gen
  | Tok.s => [Gen.s]
  | Tok.st => [Gen.s, Gen.t]

def tailToGens : List Tok → List Gen
  | [] => []
  | tok :: u => tokToGens tok ++ tailToGens u

def nfToGens (x : NF) : List Gen :=
  List.replicate x.tCount Gen.t ++ List.replicate x.aCount Gen.a ++ tailToGens x.tail

theorem evalWordAux_cons (g h : Gen) (gs : List Gen) :
    evalWordAux g (h :: gs) = mul (genToNF g) (evalWordAux h gs) := by
  simp only [evalWordAux, actGen_eq_mul]

theorem evalList_append_some {w₁ w₂ : List Gen} {x₁ x₂ : NF}
    (h₁ : evalList w₁ = some x₁) (h₂ : evalList w₂ = some x₂) :
    evalList (w₁ ++ w₂) = some (mul x₁ x₂) := by
  induction w₁ generalizing x₁ with
  | nil => simp [evalList] at h₁
  | cons g gs ih =>
    cases gs with
    | nil =>
      simp only [evalList, evalWordAux] at h₁
      injection h₁ with hx₁
      subst hx₁
      cases w₂ with
      | nil => simp [evalList] at h₂
      | cons g₂ gs₂ =>
        simp only [evalList] at h₂
        injection h₂ with hx₂
        subst hx₂
        simp only [List.singleton_append, evalList, evalWordAux_cons]
    | cons h hs =>
      simp only [evalList, evalWordAux_cons] at h₁
      injection h₁ with hx₁
      have hsub : evalList (h :: hs) = some (evalWordAux h hs) := rfl
      have ih_res := ih hsub
      cases w₂ with
      | nil => simp [evalList] at h₂
      | cons g₂ gs₂ =>
        have ih_res' : evalList ((h :: hs) ++ (g₂ :: gs₂)) =
            some (mul (evalWordAux h hs) x₂) := ih_res
        simp only [List.cons_append, evalList] at ih_res' ⊢
        injection ih_res' with hmul
        have hjoin : evalWordAux g (h :: (hs ++ g₂ :: gs₂)) =
            mul (genToNF g) (evalWordAux h (hs ++ g₂ :: gs₂)) := evalWordAux_cons g h (hs ++ g₂ :: gs₂)
        rw [hjoin, hmul, ← mul_assoc, ← hx₁]

private theorem evalTailOnly (w : List Tok) (hw : 0 < w.length) :
    evalList (tailToGens w) = some ⟨0, 0, w, by omega⟩ := by
  induction w with
  | nil => simp at hw
  | cons tw w' ihw =>
    cases w' with
    | nil =>
      cases tw
      · rfl
      · apply congrArg some; apply NF.ext <;> rfl
    | cons tw2 w'' =>
      have ihw' := ihw (by simp)
      have htok' : evalList (tokToGens tw) =
          some (match tw with | Tok.s => genS | Tok.st => ⟨0, 0, [Tok.st], by simp⟩) := by
        cases tw
        · rfl
        · apply congrArg some; apply NF.ext <;> rfl
      change evalList (tokToGens tw ++ tailToGens (tw2 :: w'')) = _
      rw [evalList_append_some htok' ihw']
      cases tw
      · rfl
      · have hst1 : actST ⟨0, 0, tw2 :: w'', by simp⟩ =
            ⟨0, 0, Tok.st :: tw2 :: w'', by simp⟩ := actST_zero rfl rfl
        apply congrArg some
        apply NF.ext <;> simp [mul, actTPow, actAPow, actTail, actTok, hst1]

private theorem evalAPos (k : Nat) :
    evalList (List.replicate (k + 1) Gen.a) = some ⟨0, k + 1, [], by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : List.replicate (k + 2) Gen.a = [Gen.a] ++ List.replicate (k + 1) Gen.a := rfl
    rw [h1, evalList_append_some (x₁ := genA) rfl ih]
    rfl

private theorem evalTPos (k : Nat) :
    evalList (List.replicate (k + 1) Gen.t) = some ⟨k + 1, 0, [], by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : List.replicate (k + 2) Gen.t = [Gen.t] ++ List.replicate (k + 1) Gen.t := rfl
    rw [h1, evalList_append_some (x₁ := genT) rfl ih]
    rfl

/-- Every element of `NF` is generated by `genA`, `genT`, `genS`. -/
theorem generated_by_three_elements (x : NF) :
    evalList (nfToGens x) = some x := by
  rcases x with ⟨p, q, u, hn⟩
  cases p with
  | zero =>
    cases q with
    | zero =>
      cases u with
      | nil => simp at hn
      | cons tok u' =>
        simpa [nfToGens] using evalTailOnly (tok :: u') (by simp)
    | succ q' =>
      cases u with
      | nil => simpa [nfToGens, tailToGens] using evalAPos q'
      | cons tok u' =>
        have h1 : nfToGens ⟨0, q' + 1, tok :: u', hn⟩ =
            List.replicate (q' + 1) Gen.a ++ tailToGens (tok :: u') := by
          simp [nfToGens]
        rw [h1, evalList_append_some (evalAPos q') (evalTailOnly (tok :: u') (by simp))]
        apply congrArg some
        apply NF.ext <;> simp [mul, actTPow, actAPow_zero_tCount (x := ⟨0, 0, tok :: u', by simp⟩) rfl, actTail]
  | succ p' =>
    cases q with
    | zero =>
      cases u with
      | nil => simpa [nfToGens, tailToGens] using evalTPos p'
      | cons tok u' =>
        have h1 : nfToGens ⟨p' + 1, 0, tok :: u', hn⟩ =
            List.replicate (p' + 1) Gen.t ++ tailToGens (tok :: u') := by
          simp [nfToGens]
        rw [h1, evalList_append_some (evalTPos p') (evalTailOnly (tok :: u') (by simp))]
        apply congrArg some
        apply NF.ext <;> simp [mul, actAPow, actTail, actTPow_tCount, actTPow_aCount, actTPow_tail]
    | succ q' =>
      cases u with
      | nil =>
        have h1 : nfToGens ⟨p' + 1, q' + 1, [], hn⟩ =
            List.replicate (p' + 1) Gen.t ++ List.replicate (q' + 1) Gen.a := by
          simp [nfToGens, tailToGens]
        rw [h1, evalList_append_some (evalTPos p') (evalAPos q')]
        apply congrArg some
        apply NF.ext <;> simp [mul, actAPow, actTail, actTPow_tCount, actTPow_aCount, actTPow_tail]
      | cons tok u' =>
        have ha_u : evalList (List.replicate (q' + 1) Gen.a ++ tailToGens (tok :: u')) =
            some ⟨0, q' + 1, tok :: u', by omega⟩ := by
          rw [evalList_append_some (evalAPos q') (evalTailOnly (tok :: u') (by simp))]
          apply congrArg some
          apply NF.ext <;> simp [mul, actTPow, actAPow_zero_tCount (x := ⟨0, 0, tok :: u', by simp⟩) rfl, actTail]
        have h1 : nfToGens ⟨p' + 1, q' + 1, tok :: u', hn⟩ =
            List.replicate (p' + 1) Gen.t ++
              (List.replicate (q' + 1) Gen.a ++ tailToGens (tok :: u')) := by
          simp [nfToGens, List.append_assoc]
        rw [h1, evalList_append_some (evalTPos p') ha_u]
        apply congrArg some
        apply NF.ext <;> simp [mul, actAPow, actTail, actTPow_tCount, actTPow_aCount, actTPow_tail]

/-! ## Universal Property of the Finite Presentation -/

section UniversalProperty

variable {M : Type} (op : M → M → M)
variable (hassoc : ∀ u v w : M, op (op u v) w = op u (op v w))
variable (ma mt ms : M)
variable (hsta : op (op ms mt) ma = ma)
variable (hstt : op (op ms mt) mt = mt)
variable (hsa  : op ms ma = ms)
variable (hat  : op ma mt = mt)

def powM (m : M) : Nat → M
  | 0 => m
  | k + 1 => op m (powM m k)

def evalTailM (mt ms : M) : List Tok → M
  | [] => ms
  | [Tok.s] => ms
  | [Tok.st] => op ms mt
  | Tok.s :: tok :: u => op ms (evalTailM mt ms (tok :: u))
  | Tok.st :: tok :: u => op (op ms mt) (evalTailM mt ms (tok :: u))

/-- Canonical lift `NF → M` for any semigroup `(M, op)` satisfying the 4 relations. -/
def liftNF (x : NF) : M :=
  match x.tCount, x.aCount, x.tail with
  | 0, 0, [] => ms
  | 0, 0, tok :: u => evalTailM op mt ms (tok :: u)
  | 0, q + 1, [] => powM op ma q
  | 0, q + 1, tok :: u => op (powM op ma q) (evalTailM op mt ms (tok :: u))
  | p + 1, 0, [] => powM op mt p
  | p + 1, 0, tok :: u => op (powM op mt p) (evalTailM op mt ms (tok :: u))
  | p + 1, q + 1, [] => op (powM op mt p) (powM op ma q)
  | p + 1, q + 1, tok :: u =>
    op (powM op mt p) (op (powM op ma q) (evalTailM op mt ms (tok :: u)))

private theorem powM_succ (m : M) (k : Nat) :
    powM op m (k + 1) = op m (powM op m k) := rfl

include hassoc hat in
private theorem op_ma_powM_mt (p : Nat) :
    op ma (powM op mt p) = powM op mt p := by
  cases p with
  | zero => exact hat
  | succ p' => rw [powM_succ, ← hassoc, hat]

include hassoc hsta in
private theorem op_ms_mt_powM_ma (q : Nat) :
    op (op ms mt) (powM op ma q) = powM op ma q := by
  cases q with
  | zero => exact hsta
  | succ q' => rw [powM_succ, ← hassoc, hsta]

include hassoc hstt in
private theorem op_ms_mt_powM_mt (p : Nat) :
    op (op ms mt) (powM op mt p) = powM op mt p := by
  cases p with
  | zero => exact hstt
  | succ p' => rw [powM_succ, ← hassoc, hstt]

include hassoc hsa in
private theorem op_ms_powM_ma (q : Nat) :
    op ms (powM op ma q) = ms := by
  induction q with
  | zero => exact hsa
  | succ q ih => rw [powM_succ, ← hassoc, hsa, ih]

include hassoc in
theorem liftNF_actT (x : NF) :
    liftNF op ma mt ms (actT x) = op mt (liftNF op ma mt ms x) := by
  rcases x with ⟨p, q, u, hn⟩
  cases p with
  | zero =>
    cases q with
    | zero =>
      cases u with
      | nil => simp at hn
      | cons t₁ u' => rfl
    | succ q' =>
      cases u <;> rfl
  | succ p' =>
    cases q with
    | zero =>
      cases u with
      | nil => rfl
      | cons t₁ u' => simp only [actT, liftNF, powM_succ, hassoc]
    | succ q' =>
      cases u with
      | nil => simp only [actT, liftNF, powM_succ, hassoc]
      | cons t₁ u' => simp only [actT, liftNF, powM_succ, hassoc]

include hassoc hat in
theorem liftNF_actA (x : NF) :
    liftNF op ma mt ms (actA x) = op ma (liftNF op ma mt ms x) := by
  rcases x with ⟨p, q, u, hn⟩
  cases p with
  | zero =>
    cases q with
    | zero =>
      cases u with
      | nil => simp at hn
      | cons t₁ u' => rfl
    | succ q' =>
      cases u with
      | nil => rfl
      | cons t₁ u' => simp only [actA, liftNF, powM_succ, hassoc]
  | succ p' =>
    cases q with
    | zero =>
      cases u with
      | nil =>
        simp only [actA, liftNF]
        exact (op_ma_powM_mt op hassoc ma mt hat p').symm
      | cons t₁ u' =>
        simp only [actA, liftNF, ← hassoc]
        rw [op_ma_powM_mt op hassoc ma mt hat p']
    | succ q' =>
      cases u with
      | nil =>
        simp only [actA, liftNF, ← hassoc]
        rw [op_ma_powM_mt op hassoc ma mt hat p']
      | cons t₁ u' =>
        simp only [actA, liftNF, ← hassoc]
        rw [op_ma_powM_mt op hassoc ma mt hat p']

include hassoc hsta hstt in
theorem liftNF_actST (x : NF) :
    liftNF op ma mt ms (actST x) = op (op ms mt) (liftNF op ma mt ms x) := by
  rcases x with ⟨p, q, u, hn⟩
  cases p with
  | zero =>
    cases q with
    | zero =>
      cases u with
      | nil => simp at hn
      | cons t₁ u' =>
        rw [actST_zero rfl rfl]
        rfl
    | succ q' =>
      rw [actST_of_pos (Or.inr (Nat.succ_pos q'))]
      cases u with
      | nil =>
        simp only [liftNF]
        exact (op_ms_mt_powM_ma op hassoc ma mt ms hsta q').symm
      | cons t₁ u' =>
        simp only [liftNF, ← hassoc]
        rw [op_ms_mt_powM_ma op hassoc ma mt ms hsta q']
  | succ p' =>
    rw [actST_of_pos (Or.inl (Nat.succ_pos p'))]
    cases q with
    | zero =>
      cases u with
      | nil =>
        simp only [liftNF]
        exact (op_ms_mt_powM_mt op hassoc mt ms hstt p').symm
      | cons t₁ u' =>
        simp only [liftNF, ← hassoc]
        rw [op_ms_mt_powM_mt op hassoc mt ms hstt p']
    | succ q' =>
      cases u with
      | nil =>
        simp only [liftNF, ← hassoc]
        rw [op_ms_mt_powM_mt op hassoc mt ms hstt p']
      | cons t₁ u' =>
        simp only [liftNF, ← hassoc]
        rw [op_ms_mt_powM_mt op hassoc mt ms hstt p']

include hassoc hsta hstt hsa in
theorem liftNF_actS (x : NF) :
    liftNF op ma mt ms (actS x) = op ms (liftNF op ma mt ms x) := by
  rcases x with ⟨p, q, u, hn⟩
  cases p with
  | zero =>
    cases q with
    | zero =>
      cases u with
      | nil => simp at hn
      | cons t₁ u' => rfl
    | succ q' =>
      cases u with
      | nil =>
        simp only [actS, liftNF]
        exact (op_ms_powM_ma op hassoc ma ms hsa q').symm
      | cons t₁ u' =>
        simp only [actS, liftNF, ← hassoc]
        rw [op_ms_powM_ma op hassoc ma ms hsa q']
        rfl
  | succ p' =>
    cases p' with
    | zero =>
      cases q with
      | zero =>
        cases u with
        | nil => rfl
        | cons t₁ u' =>
          simp only [actS, liftNF, powM, evalTailM, hassoc]
      | succ q' =>
        cases u with
        | nil =>
          simp only [actS, liftNF, powM, ← hassoc]
          exact (op_ms_mt_powM_ma op hassoc ma mt ms hsta q').symm
        | cons t₁ u' =>
          simp only [actS, liftNF, powM, ← hassoc]
          rw [op_ms_mt_powM_ma op hassoc ma mt ms hsta q']
    | succ p'' =>
      cases q with
      | zero =>
        cases u with
        | nil =>
          simp only [actS, liftNF, powM_succ, ← hassoc]
          exact (op_ms_mt_powM_mt op hassoc mt ms hstt p'').symm
        | cons t₁ u' =>
          simp only [actS, liftNF, powM_succ, ← hassoc]
          rw [op_ms_mt_powM_mt op hassoc mt ms hstt p'']
      | succ q' =>
        cases u with
        | nil =>
          simp only [actS, liftNF, powM_succ, ← hassoc]
          rw [op_ms_mt_powM_mt op hassoc mt ms hstt p'']
        | cons t₁ u' =>
          simp only [actS, liftNF, powM_succ, ← hassoc]
          rw [op_ms_mt_powM_mt op hassoc mt ms hstt p'']

include hassoc hsta hstt hsa in
theorem liftNF_actTok (tok : Tok) (y : NF) :
    liftNF op ma mt ms (actTok tok y) =
      op (match tok with | Tok.s => ms | Tok.st => op ms mt) (liftNF op ma mt ms y) := by
  cases tok with
  | s => exact liftNF_actS op hassoc ma mt ms hsta hstt hsa y
  | st => exact liftNF_actST op hassoc ma mt ms hsta hstt y

include hassoc hsta hstt hsa in
theorem liftNF_actTail_nonempty (tok : Tok) (u : List Tok) (y : NF) :
    liftNF op ma mt ms (actTail (tok :: u) y) =
      op (evalTailM op mt ms (tok :: u)) (liftNF op ma mt ms y) := by
  induction u generalizing tok with
  | nil =>
    cases tok <;> simpa [actTail, evalTailM] using liftNF_actTok op hassoc ma mt ms hsta hstt hsa _ y
  | cons t₂ u' ih =>
    have ih' := ih t₂
    rw [show actTail (tok :: t₂ :: u') y = actTok tok (actTail (t₂ :: u') y) from rfl]
    rw [liftNF_actTok op hassoc ma mt ms hsta hstt hsa tok (actTail (t₂ :: u') y), ih', ← hassoc]
    cases tok <;> rfl

include hassoc hat in
theorem liftNF_actAPow (q : Nat) (y : NF) :
    liftNF op ma mt ms (actAPow (q + 1) y) =
      op (powM op ma q) (liftNF op ma mt ms y) := by
  induction q with
  | zero =>
    simpa [actAPow, powM] using liftNF_actA op hassoc ma mt ms hat y
  | succ q ih =>
    change liftNF op ma mt ms (actA (actAPow (q + 1) y)) =
           op (op ma (powM op ma q)) (liftNF op ma mt ms y)
    rw [liftNF_actA op hassoc ma mt ms hat, ih, hassoc]

include hassoc in
theorem liftNF_actTPow (p : Nat) (y : NF) :
    liftNF op ma mt ms (actTPow (p + 1) y) =
      op (powM op mt p) (liftNF op ma mt ms y) := by
  induction p with
  | zero =>
    simpa [actTPow, powM] using liftNF_actT op hassoc ma mt ms y
  | succ p ih =>
    change liftNF op ma mt ms (actT (actTPow (p + 1) y)) =
           op (op mt (powM op mt p)) (liftNF op ma mt ms y)
    rw [liftNF_actT op hassoc ma mt ms, ih, hassoc]

include hassoc hsta hstt hsa hat in
theorem liftNF_mul (x y : NF) :
    liftNF op ma mt ms (mul x y) = op (liftNF op ma mt ms x) (liftNF op ma mt ms y) := by
  rcases x with ⟨p, q, u, hn⟩
  cases p with
  | zero =>
    cases q with
    | zero =>
      cases u with
      | nil => simp at hn
      | cons t₁ u' =>
        simpa [mul, actTPow, actAPow, liftNF] using
          liftNF_actTail_nonempty op hassoc ma mt ms hsta hstt hsa t₁ u' y
    | succ q' =>
      cases u with
      | nil =>
        simpa [mul, actTPow, actTail, liftNF] using
          liftNF_actAPow op hassoc ma mt ms hat q' y
      | cons t₁ u' =>
        have h1 : liftNF op ma mt ms (mul ⟨0, q' + 1, t₁ :: u', hn⟩ y) =
            op (op (powM op ma q') (evalTailM op mt ms (t₁ :: u'))) (liftNF op ma mt ms y) := by
          simp only [mul, actTPow]
          rw [liftNF_actAPow op hassoc ma mt ms hat q',
              liftNF_actTail_nonempty op hassoc ma mt ms hsta hstt hsa t₁ u' y, ← hassoc]
        exact h1
  | succ p' =>
    cases q with
    | zero =>
      cases u with
      | nil =>
        simpa [mul, actAPow, actTail, liftNF] using
          liftNF_actTPow op hassoc ma mt ms p' y
      | cons t₁ u' =>
        have h1 : liftNF op ma mt ms (mul ⟨p' + 1, 0, t₁ :: u', hn⟩ y) =
            op (op (powM op mt p') (evalTailM op mt ms (t₁ :: u'))) (liftNF op ma mt ms y) := by
          simp only [mul, actAPow]
          rw [liftNF_actTPow op hassoc ma mt ms p',
              liftNF_actTail_nonempty op hassoc ma mt ms hsta hstt hsa t₁ u' y, ← hassoc]
        exact h1
    | succ q' =>
      cases u with
      | nil =>
        have h1 : liftNF op ma mt ms (mul ⟨p' + 1, q' + 1, [], hn⟩ y) =
            op (op (powM op mt p') (powM op ma q')) (liftNF op ma mt ms y) := by
          simp only [mul, actTail]
          rw [liftNF_actTPow op hassoc ma mt ms p',
              liftNF_actAPow op hassoc ma mt ms hat q', ← hassoc]
        exact h1
      | cons t₁ u' =>
        have h1 : liftNF op ma mt ms (mul ⟨p' + 1, q' + 1, t₁ :: u', hn⟩ y) =
            op (op (powM op mt p') (op (powM op ma q') (evalTailM op mt ms (t₁ :: u'))))
              (liftNF op ma mt ms y) := by
          simp only [mul]
          rw [liftNF_actTPow op hassoc ma mt ms p',
              liftNF_actAPow op hassoc ma mt ms hat q',
              liftNF_actTail_nonempty op hassoc ma mt ms hsta hstt hsa t₁ u' y, ← hassoc, ← hassoc]
          rw [hassoc (powM op mt p')]
        exact h1

private theorem hom_eq_liftNF_aux (ψ : NF → M)
    (hmul : ∀ x y : NF, ψ (mul x y) = op (ψ x) (ψ y))
    (ha : ψ genA = ma) (ht : ψ genT = mt) (hs : ψ genS = ms) :
    (∀ u : List Tok, (hu : 0 < u.length) →
      ψ ⟨0, 0, u, by omega⟩ = evalTailM op mt ms u) ∧
    (∀ q : Nat, ψ ⟨0, q + 1, [], by omega⟩ = powM op ma q) ∧
    (∀ p : Nat, ψ ⟨p + 1, 0, [], by omega⟩ = powM op mt p) := by
  have htail : ∀ u : List Tok, (hu : 0 < u.length) →
      ψ ⟨0, 0, u, by omega⟩ = evalTailM op mt ms u := by
    intro u hu
    induction u with
    | nil => simp at hu
    | cons tok u' ih =>
      cases u' with
      | nil =>
        cases tok
        · exact hs
        · have heq : (⟨0, 0, [Tok.st], by simp⟩ : NF) = mul genS genT := by decide
          rw [heq, hmul, hs, ht]; rfl
      | cons t₂ u'' =>
        have ih' := ih (by simp)
        cases tok with
        | s =>
          have heq : (⟨0, 0, Tok.s :: t₂ :: u'', by simp⟩ : NF) =
              mul genS ⟨0, 0, t₂ :: u'', by simp⟩ := rfl
          rw [heq, hmul, hs, ih']; rfl
        | st =>
          have heq : (⟨0, 0, Tok.st :: t₂ :: u'', by simp⟩ : NF) =
              mul ⟨0, 0, [Tok.st], by simp⟩ ⟨0, 0, t₂ :: u'', by simp⟩ := by
            have hst1 : actST ⟨0, 0, t₂ :: u'', by simp⟩ =
                ⟨0, 0, Tok.st :: t₂ :: u'', by simp⟩ := actST_zero rfl rfl
            apply NF.ext <;> simp [mul, actTPow, actAPow, actTail, actTok, hst1]
          have hst : (⟨0, 0, [Tok.st], by simp⟩ : NF) = mul genS genT := by decide
          rw [heq, hmul, hst, hmul, hs, ht, ih']; rfl
  have hpowA : ∀ q : Nat, ψ ⟨0, q + 1, [], by omega⟩ = powM op ma q := by
    intro q
    induction q with
    | zero => exact ha
    | succ q ih =>
      have heq : (⟨0, q + 2, [], by omega⟩ : NF) = mul genA ⟨0, q + 1, [], by omega⟩ := rfl
      rw [heq, hmul, ha, ih]; rfl
  have hpowT : ∀ p : Nat, ψ ⟨p + 1, 0, [], by omega⟩ = powM op mt p := by
    intro p
    induction p with
    | zero => exact ht
    | succ p ih =>
      have heq : (⟨p + 2, 0, [], by omega⟩ : NF) = mul genT ⟨p + 1, 0, [], by omega⟩ := rfl
      rw [heq, hmul, ht, ih]; rfl
  exact ⟨htail, hpowA, hpowT⟩

include hassoc hsta hstt hsa hat in
/-- Exact universal property: `NF` is the free semigroup on `{a, t, s}` modulo
`sta = a`, `stt = t`, `sa = s`, `at = t`. -/
theorem universal_property :
    ∃ φ : NF → M,
      (∀ x y : NF, φ (mul x y) = op (φ x) (φ y)) ∧
      φ genA = ma ∧ φ genT = mt ∧ φ genS = ms ∧
      ∀ ψ : NF → M,
        (∀ x y : NF, ψ (mul x y) = op (ψ x) (ψ y)) →
        ψ genA = ma → ψ genT = mt → ψ genS = ms →
        ∀ x : NF, ψ x = φ x := by
  refine ⟨liftNF op ma mt ms, liftNF_mul op hassoc ma mt ms hsta hstt hsa hat,
    rfl, rfl, rfl, ?_⟩
  intro ψ hmul ha ht hs x
  have ⟨htail, hpowA, hpowT⟩ := hom_eq_liftNF_aux op ma mt ms ψ hmul ha ht hs
  rcases x with ⟨p, q, u, hn⟩
  cases p with
  | zero =>
    cases q with
    | zero =>
      cases u with
      | nil => simp at hn
      | cons t₁ u' => simpa [liftNF] using htail (t₁ :: u') (by simp)
    | succ q' =>
      cases u with
      | nil => simpa [liftNF] using hpowA q'
      | cons t₁ u' =>
        have heq : (⟨0, q' + 1, t₁ :: u', hn⟩ : NF) =
            mul ⟨0, q' + 1, [], by omega⟩ ⟨0, 0, t₁ :: u', by simp⟩ := by
          apply NF.ext <;> simp [mul, actTPow, actAPow_zero_tCount (x := ⟨0, 0, t₁ :: u', by simp⟩) rfl, actTail]
        have hlhs : ψ ⟨0, q' + 1, t₁ :: u', hn⟩ = op (powM op ma q') (evalTailM op mt ms (t₁ :: u')) := by
          rw [heq, hmul, hpowA q', htail (t₁ :: u') (by simp)]
        exact hlhs
  | succ p' =>
    cases q with
    | zero =>
      cases u with
      | nil => simpa [liftNF] using hpowT p'
      | cons t₁ u' =>
        have heq : (⟨p' + 1, 0, t₁ :: u', hn⟩ : NF) =
            mul ⟨p' + 1, 0, [], by omega⟩ ⟨0, 0, t₁ :: u', by simp⟩ := by
          apply NF.ext <;> simp [mul, actAPow, actTPow_tCount, actTPow_aCount, actTPow_tail, actTail]
        have hlhs : ψ ⟨p' + 1, 0, t₁ :: u', hn⟩ = op (powM op mt p') (evalTailM op mt ms (t₁ :: u')) := by
          rw [heq, hmul, hpowT p', htail (t₁ :: u') (by simp)]
        exact hlhs
    | succ q' =>
      cases u with
      | nil =>
        have heq : (⟨p' + 1, q' + 1, [], hn⟩ : NF) =
            mul ⟨p' + 1, 0, [], by omega⟩ ⟨0, q' + 1, [], by omega⟩ := by
          apply NF.ext <;> simp [mul, actAPow, actTPow_tCount, actTPow_aCount, actTPow_tail, actTail]
        have hlhs : ψ ⟨p' + 1, q' + 1, [], hn⟩ = op (powM op mt p') (powM op ma q') := by
          rw [heq, hmul, hpowT p', hpowA q']
        exact hlhs
      | cons t₁ u' =>
        have hinner : mul ⟨0, q' + 1, [], by omega⟩ ⟨0, 0, t₁ :: u', by simp⟩ =
            ⟨0, q' + 1, t₁ :: u', by omega⟩ := by
          apply NF.ext <;> simp [mul, actTPow, actAPow_zero_tCount (x := ⟨0, 0, t₁ :: u', by simp⟩) rfl, actTail]
        have heq : (⟨p' + 1, q' + 1, t₁ :: u', hn⟩ : NF) =
            mul ⟨p' + 1, 0, [], by omega⟩
              (mul ⟨0, q' + 1, [], by omega⟩ ⟨0, 0, t₁ :: u', by simp⟩) := by
          rw [hinner]
          apply NF.ext <;> simp [mul, actAPow, actTPow_tCount, actTPow_aCount, actTPow_tail, actTail]
        have hlhs : ψ ⟨p' + 1, q' + 1, t₁ :: u', hn⟩ =
            op (powM op mt p') (op (powM op ma q') (evalTailM op mt ms (t₁ :: u'))) := by
          rw [heq, hmul, hmul, hpowT p', hpowA q', htail (t₁ :: u') (by simp)]
        exact hlhs

end UniversalProperty

/-! ## Idempotent-Freeness (`∀ x : NF, mul x x ≠ x`) -/

def sCount : List Tok → Nat
  | [] => 0
  | Tok.s :: u => sCount u + 1
  | Tok.st :: u => sCount u

/-- Homomorphism `x ↦ #s(u) - p` to `(ℤ, +)`. -/
def bal (x : NF) : Int :=
  (sCount x.tail : Int) - (x.tCount : Int)

theorem bal_actT (x : NF) : bal (actT x) = bal x - 1 := by
  simp only [bal, actT, Int.natCast_add]; omega

theorem bal_actA (x : NF) : bal (actA x) = bal x := by
  rcases x with ⟨p, q, u, hn⟩
  cases p <;> simp [bal, actA]

theorem bal_actST (x : NF) : bal (actST x) = bal x := by
  unfold actST
  split
  · next hc => simp [bal, sCount, hc.1]
  · rfl

theorem bal_actS (x : NF) : bal (actS x) = bal x + 1 := by
  rcases x with ⟨p, q, u, hn⟩
  cases p with
  | zero => simp [bal, actS, sCount, Int.natCast_add]
  | succ p' =>
    cases p' with
    | zero =>
      cases q with
      | zero => simp [bal, actS, sCount]
      | succ q' => simp [bal, actS]
    | succ p'' => simp [bal, actS, Int.natCast_add]; omega

theorem bal_actTail (u : List Tok) (x : NF) :
    bal (actTail u x) = (sCount u : Int) + bal x := by
  induction u with
  | nil => simp [actTail, sCount]
  | cons tok u ih =>
    cases tok with
    | s => simp only [actTail, actTok, bal_actS, ih, sCount, Int.natCast_add]; omega
    | st => simp only [actTail, actTok, bal_actST, ih, sCount]

theorem bal_actAPow (n : Nat) (x : NF) : bal (actAPow n x) = bal x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [actAPow, bal_actA, ih]

theorem bal_actTPow (n : Nat) (x : NF) : bal (actTPow n x) = bal x - n := by
  induction n with
  | zero => simp [actTPow]
  | succ n ih => simp [actTPow, bal_actT, ih, Int.natCast_add]; omega

theorem bal_mul (x y : NF) : bal (mul x y) = bal x + bal y := by
  unfold mul
  rw [bal_actTPow, bal_actAPow, bal_actTail]
  simp only [bal]
  omega

private theorem actS_pos_pos (tRem aRem : Nat) (u : List Tok) (hn : (tRem + 1) + (aRem + 1) + u.length > 0) :
    actS ⟨tRem + 1, aRem + 1, u, hn⟩ = ⟨tRem, aRem + 1, u, by omega⟩ := by
  cases tRem <;> rfl

/-- Action of `actTail` when `0 < w.aCount` and `sCount u ≤ w.tCount`. -/
theorem actTail_pos_aCount (u : List Tok) (w : NF)
    (ha : 0 < w.aCount) (hs : sCount u ≤ w.tCount) :
    actTail u w = ⟨w.tCount - sCount u, w.aCount, w.tail, by omega⟩ := by
  induction u with
  | nil =>
    apply NF.ext <;> simp [actTail, sCount]
  | cons tok u ih =>
    have hs' : sCount u ≤ w.tCount := by
      cases tok <;> simp [sCount] at hs <;> omega
    have ih_res := ih hs'
    cases tok with
    | st =>
      simp only [actTail, actTok, ih_res, sCount]
      exact actST_of_pos (Or.inr ha)
    | s =>
      simp only [sCount] at hs
      have hge1 : 1 ≤ w.tCount - sCount u := by omega
      simp only [actTail, actTok, ih_res]
      obtain ⟨aRem, ha1⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ha)
      have hstep : actS ⟨w.tCount - sCount u, w.aCount, w.tail, by omega⟩ =
          ⟨w.tCount - (sCount u + 1), w.aCount, w.tail, by omega⟩ := by
        have hpre : (⟨w.tCount - sCount u, w.aCount, w.tail, by omega⟩ : NF) =
            (⟨(w.tCount - (sCount u + 1)) + 1, aRem + 1, w.tail, by omega⟩ : NF) := by
          apply NF.ext <;> simp [ha1] <;> omega
        rw [hpre, actS_pos_pos]
        apply NF.ext <;> simp [ha1] <;> omega
      simpa [sCount] using hstep

/-- Squaring a balanced normal form with `aCount > 0` doubles `aCount`. -/
theorem mul_self_pos_aCount {x : NF} (hbal : bal x = 0) (ha : 0 < x.aCount) :
    (mul x x).aCount = 2 * x.aCount := by
  have hs : sCount x.tail = x.tCount := by
    simp only [bal] at hbal; omega
  have ht : actTail x.tail x = ⟨0, x.aCount, x.tail, by omega⟩ := by
    rw [actTail_pos_aCount x.tail x ha (by omega)]
    apply NF.ext <;> simp [hs]
  unfold mul
  rw [ht, actAPow_zero_tCount (x := ⟨0, x.aCount, x.tail, by omega⟩) rfl, actTPow_aCount]
  simp; omega

private theorem actTail_pure_st_counts (u : List Tok) (w : NF)
    (hs : sCount u = 0) (ht : w.tCount = 0) (ha : w.aCount = 0) :
    (actTail u w).tCount = 0 ∧ (actTail u w).aCount = 0 := by
  induction u with
  | nil => exact ⟨ht, ha⟩
  | cons tok u ih =>
    cases tok with
    | s => simp [sCount] at hs
    | st =>
      have ⟨ht', ha'⟩ := ih hs
      simp only [actTail, actTok, actST_zero ht' ha']
      exact ⟨by simp, by simp⟩

/-- Action of `actTail` when `w.tCount = 0` and `sCount u = 0` (`u` consists purely of `Tok.st`). -/
theorem actTail_pure_st_zero (u : List Tok) (w : NF)
    (hs : sCount u = 0) (ht : w.tCount = 0) (ha : w.aCount = 0) :
    (actTail u w).tail.length = u.length + w.tail.length := by
  induction u with
  | nil => simp [actTail]
  | cons tok u ih =>
    cases tok with
    | s => simp [sCount] at hs
    | st =>
      have ih' := ih hs
      have ⟨ht', ha'⟩ := actTail_pure_st_counts u w hs ht ha
      simp only [actTail, actTok, actST_zero ht' ha', List.length_cons, ih']
      omega

/-- Action of `actTail` when `w.aCount = 0` and `sCount u ≤ w.tCount`. -/
theorem actTail_zero_aCount_bounds (u : List Tok) (w : NF)
    (ha : w.aCount = 0) (hs : sCount u ≤ w.tCount) :
    (actTail u w).aCount = 0 ∧
    (actTail u w).tCount = w.tCount - sCount u ∧
    w.tail.length ≤ (actTail u w).tail.length := by
  induction u with
  | nil => simp [actTail, sCount, ha]
  | cons tok u ih =>
    have hs' : sCount u ≤ w.tCount := by
      cases tok <;> simp [sCount] at hs <;> omega
    have ⟨iha, iht, ihl⟩ := ih hs'
    rcases hsub : actTail u w with ⟨tp, tq, tu, th⟩
    rw [hsub] at iha iht ihl
    simp only at iha iht ihl
    have htq0 : tq = 0 := iha
    cases tok with
    | st =>
      cases tp with
      | zero =>
        have hst : actST ⟨0, tq, tu, th⟩ = ⟨0, 0, Tok.st :: tu, by simp⟩ := actST_zero rfl htq0
        simp only [actTail, actTok, hsub, hst, sCount, List.length_cons]
        exact ⟨by simp, iht, by omega⟩
      | succ tp' =>
        have hst : actST ⟨tp' + 1, tq, tu, th⟩ = ⟨tp' + 1, tq, tu, th⟩ :=
          actST_of_pos (Or.inl (Nat.succ_pos tp'))
        simp only [actTail, actTok, hsub, hst, sCount]
        exact ⟨htq0, iht, by omega⟩
    | s =>
      simp only [sCount] at hs
      cases tp with
      | zero => omega
      | succ tp' =>
        cases tp' with
        | zero =>
          have heq : (⟨1, tq, tu, th⟩ : NF) = ⟨1, 0, tu, by omega⟩ := by
            apply NF.ext <;> simp [htq0]
          simp only [actTail, actTok, hsub, heq, actS, sCount, List.length_cons]
          exact ⟨by simp, by omega, by omega⟩
        | succ tp'' =>
          simp only [actTail, actTok, hsub, actS, sCount]
          exact ⟨htq0, by omega, ihl⟩

/-- Strictly increases `.tail.length` when `sCount u = w.tCount > 0` and `w.aCount = 0`. -/
theorem actTail_zero_aCount_strict (u : List Tok) (w : NF)
    (ha : w.aCount = 0) (ht : 0 < w.tCount) (hs : sCount u = w.tCount) :
    w.tail.length < (actTail u w).tail.length := by
  induction u with
  | nil => simp [sCount] at hs; omega
  | cons tok u ih =>
    cases tok with
    | st =>
      simp only [sCount] at hs
      have hih := ih hs
      rcases hsub : actTail u w with ⟨tp, tq, tu, th⟩
      rw [hsub] at hih
      simp only at hih
      by_cases h0 : tp = 0 ∧ tq = 0
      · have hst : actST ⟨tp, tq, tu, th⟩ = ⟨0, 0, Tok.st :: tu, by simp⟩ :=
          actST_zero h0.1 h0.2
        simp only [actTail, actTok, hsub, hst, List.length_cons]
        omega
      · have hpos : 0 < (⟨tp, tq, tu, th⟩ : NF).tCount ∨ 0 < (⟨tp, tq, tu, th⟩ : NF).aCount := by
          dsimp; omega
        simp only [actTail, actTok, hsub, actST_of_pos hpos]
        exact hih
    | s =>
      simp only [sCount] at hs
      have ⟨iha, iht, ihl⟩ := actTail_zero_aCount_bounds u w ha (by omega)
      rcases hsub : actTail u w with ⟨tp, tq, tu, th⟩
      rw [hsub] at iha iht ihl
      simp only at iha iht ihl
      have htp1 : tp = 1 := by omega
      have htq0 : tq = 0 := iha
      have heq : (⟨tp, tq, tu, th⟩ : NF) = ⟨1, 0, tu, by omega⟩ := by
        apply NF.ext <;> simp [htp1, htq0]
      simp only [actTail, actTok, hsub, heq, actS, List.length_cons]
      omega

/-- Squaring any element of `NF` never returns the same element: `S` is idempotent-free. -/
theorem no_idempotent (x : NF) : mul x x ≠ x := by
  intro heq
  have hbal_eq : bal (mul x x) = bal x := congrArg bal heq
  rw [bal_mul] at hbal_eq
  have hbal0 : bal x = 0 := by omega
  have hs : sCount x.tail = x.tCount := by
    simp only [bal] at hbal0; omega
  rcases h_a : x.aCount with _ | a'
  · rcases h_t : x.tCount with _ | t'
    · have hlen := congrArg (fun z : NF => z.tail.length) heq
      simp only [mul, h_t, h_a, actTPow, actAPow] at hlen
      rw [actTail_pure_st_zero x.tail x (by omega) h_t h_a] at hlen
      have hxlen : 0 < x.tail.length := by have := x.nonempty; omega
      omega
    · have hlen := congrArg (fun z : NF => z.tail.length) heq
      simp only [mul, h_a, actAPow, actTPow_tail] at hlen
      have hstrict := actTail_zero_aCount_strict x.tail x h_a (by omega) hs
      omega
  · have ha2 := congrArg NF.aCount heq
    rw [mul_self_pos_aCount hbal0 (by omega)] at ha2
    omega

/-! ## Strict Natural Partial Order and Infinite Strictly Descending Chain -/

/-- Natural strict partial order on an idempotent-free semigroup (`x < y` iff `x = xy = yx`). -/
def lt (x y : NF) : Prop :=
  x = mul x y ∧ x = mul y x

theorem lt_irrefl (x : NF) : ¬ lt x x := by
  intro h
  exact no_idempotent x h.1.symm

theorem lt_trans {x y z : NF} (hxy : lt x y) (hyz : lt y z) : lt x z := by
  constructor
  · calc x = mul x y := hxy.1
      _ = mul x (mul y z) := by rw [← hyz.1]
      _ = mul (mul x y) z := (mul_assoc x y z).symm
      _ = mul x z := by rw [← hxy.1]
  · calc x = mul y x := hxy.2
      _ = mul (mul z y) x := by rw [← hyz.2]
      _ = mul z (mul y x) := mul_assoc z y x
      _ = mul z x := by rw [← hxy.2]

theorem lt_asymm {x y : NF} (hxy : lt x y) : ¬ lt y x := by
  intro hyx
  exact lt_irrefl x (lt_trans hxy hyx)

/-- Explicit infinite chain elements `a_k = t^k a s^k`. -/
def chainElem (k : Nat) : NF :=
  ⟨k, 1, List.replicate k Tok.s, by omega⟩

private theorem sCount_replicate_s (m : Nat) :
    sCount (List.replicate m Tok.s) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, sCount, ih]

theorem mul_chainElem_succ_left (k : Nat) :
    mul (chainElem (k + 1)) (chainElem k) = chainElem (k + 1) := by
  have hstep : actTail (List.replicate k Tok.s) (chainElem k) =
      ⟨0, 1, List.replicate k Tok.s, by omega⟩ := by
    rw [actTail_pos_aCount (List.replicate k Tok.s) (chainElem k) (by simp [chainElem])
        (by simp [chainElem, sCount_replicate_s])]
    apply NF.ext <;> simp [chainElem, sCount_replicate_s]
  unfold mul chainElem
  simp only [List.replicate_succ, actTail, actTok]
  change actTPow (k + 1) (actAPow 1 (actS (actTail (List.replicate k Tok.s) (chainElem k)))) =
         ⟨k + 1, 1, Tok.s :: List.replicate k Tok.s, by omega⟩
  rw [hstep]
  apply NF.ext
  · simp [actS, actAPow, actA, actTPow_tCount]
  · simp [actS, actAPow, actA, actTPow_aCount]
  · simp [actS, actAPow, actA, actTPow_tail]

theorem mul_chainElem_succ_right (k : Nat) :
    mul (chainElem k) (chainElem (k + 1)) = chainElem (k + 1) := by
  unfold mul chainElem
  rw [actTail_pos_aCount (List.replicate k Tok.s)
        ⟨k + 1, 1, List.replicate (k + 1) Tok.s, by omega⟩
        (by simp) (by simp [sCount_replicate_s])]
  simp only [sCount_replicate_s, show k + 1 - k = 1 by omega]
  apply NF.ext
  · simp [actAPow, actA, actTPow_tCount]; omega
  · simp [actAPow, actA, actTPow_aCount]
  · simp [actAPow, actA, actTPow_tail]

theorem chainElem_lt_succ (k : Nat) : lt (chainElem (k + 1)) (chainElem k) :=
  ⟨(mul_chainElem_succ_left k).symm, (mul_chainElem_succ_right k).symm⟩

theorem chainElem_lt {i j : Nat} (hij : i < j) : lt (chainElem j) (chainElem i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with
    | inl h => subst h; exact chainElem_lt_succ i
    | inr h => exact lt_trans (chainElem_lt_succ j) (ih h)

/-- Chains of arbitrary finite length `n` exist in `NF`. -/
theorem exists_chain_of_length (n : Nat) :
    ∃ f : Fin n → NF, ∀ i j : Fin n, i.val < j.val → lt (f j) (f i) :=
  ⟨fun i => chainElem i.val, fun _ _ hij => chainElem_lt hij⟩

/-- **Main Refutation (Borisov's Problem 3.11, The Lyapin's Notebook):**
There exists a 3-generator, 4-relation finitely presented semigroup `(NF, mul)`
that has zero idempotents yet has no finite upper bound `r : Nat` on chain length
(i.e. infinite chain rank). -/
theorem borisov_problem_3_11_disproof :
    (∀ x y z : NF, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x : NF, evalList (nfToGens x) = some x) ∧
    (mul (mul genS genT) genA = genA ∧
     mul (mul genS genT) genT = genT ∧
     mul genS genA = genS ∧
     mul genA genT = genT) ∧
    (∀ x : NF, mul x x ≠ x) ∧
    (¬ ∃ r : Nat, ∀ n : Nat, ∀ f : Fin n → NF,
      (∀ i j : Fin n, i.val < j.val → lt (f j) (f i)) → n ≤ r) := by
  refine ⟨mul_assoc, generated_by_three_elements, ⟨rel_sta, rel_stt, rel_sa, rel_at⟩,
    no_idempotent, ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨f, hf⟩ := exists_chain_of_length (r + 1)
  have hle := hr (r + 1) f hf
  omega

end BorisovChainRank
