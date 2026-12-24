/-
  Graph-level |C| < n avoiding-walk bound (`avoids_C_walk_weight_ge`),
  `proper_scc_converged_at_sq` (n >= 3), and n = 2 six extremals (`six_ext2_distinct`,
  `Ext2_C1_not_conv_1`, `Ext2_C1_conv_2`).
  Pure Lean 4 Core — zero imports, zero sorry.
-/

namespace WielandtProperSCC

theorem sub1_lt {x m : Nat} (hx : x ≠ 0) (hlt : x < m + 1) : x - 1 < m := by
  cases x with
  | zero => exact absurd rfl hx
  | succ x' => exact Nat.lt_of_succ_lt_succ hlt

theorem sub_sub1 {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : b - a = (b - 1) - (a - 1) := by
  cases a with
  | zero => exact absurd rfl ha
  | succ a' =>
    cases b with
    | zero => exact absurd rfl hb
    | succ b' => exact Nat.succ_sub_succ b' a'

/-- Pigeonhole principle on Fin: any function Fin (r + 1) -> Fin r has a collision. -/
theorem pigeonhole_fin : ∀ (r : Nat) (f : Fin (r + 1) → Fin r),
    ∃ i j : Fin (r + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | r + 1, f => by
    let last : Fin (r + 2) := ⟨r + 1, Nat.lt_succ_self (r + 1)⟩
    by_cases hHit : ∃ i : Fin (r + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
    · rcases hHit with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, i.isLt, hi⟩
    · have hgt_ne : ∀ (i : Fin (r + 1)), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f last :=
        fun i heq => hHit ⟨i, heq⟩
      have hsub_lt : ∀ (a b : Nat), b < r + 1 → a < b → b - 1 < r := fun a b hb hab => by
        cases b with
        | zero => exact absurd hab (Nat.not_lt_zero a)
        | succ b' => exact Nat.lt_of_succ_lt_succ hb
      let g' : Fin (r + 1) → Fin r := fun i =>
        let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : y.val < (f last).val then
          ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (f last).isLt)⟩
        else
          ⟨y.val - 1, hsub_lt (f last).val y.val y.isLt (by
            cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with
            | inl h => exact h
            | inr h => exact absurd (Fin.ext h.symm) (hgt_ne i))⟩
      rcases pigeonhole_fin r g' with ⟨i, j, hij, hEq⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
      have hVal : (g' i).val = (g' j).val := congrArg Fin.val hEq
      dsimp only [g'] at hVal
      by_cases hi : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < (f last).val <;>
      by_cases hj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < (f last).val
      · simp only [dite_eq_left_of_eq_true, eq_true hi, eq_true hj] at hVal
        exact Fin.ext hVal
      · simp only [dite_eq_left_of_eq_true, dite_eq_right_of_eq_false, eq_true hi, eq_false hj] at hVal
        have hjgt : (f last).val < (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
          cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hj) with
          | inl h => exact h
          | inr h => exact absurd (Fin.ext h.symm) (hgt_ne j)
        have h1 : (f last).val ≤ (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1 :=
          Nat.le_sub_one_of_lt hjgt
        exact absurd (Nat.lt_of_le_of_lt h1 (hVal ▸ hi)) (Nat.lt_irrefl _)
      · simp only [dite_eq_left_of_eq_true, dite_eq_right_of_eq_false, eq_false hi, eq_true hj] at hVal
        have higt : (f last).val < (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val := by
          cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hi) with
          | inl h => exact h
          | inr h => exact absurd (Fin.ext h.symm) (hgt_ne i)
        have h1 : (f last).val ≤ (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val - 1 :=
          Nat.le_sub_one_of_lt higt
        exact absurd (Nat.lt_of_le_of_lt h1 (hVal.symm ▸ hj)) (Nat.lt_irrefl _)
      · simp only [dite_eq_right_of_eq_false, eq_false hi, eq_false hj] at hVal
        have higt : (f last).val < (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val := by
          cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hi) with
          | inl h => exact h
          | inr h => exact absurd (Fin.ext h.symm) (hgt_ne i)
        have hjgt : (f last).val < (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
          cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hj) with
          | inl h => exact h
          | inr h => exact absurd (Fin.ext h.symm) (hgt_ne j)
        have hi1 : 1 ≤ (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val :=
          Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) higt)
        have hj1 : 1 ≤ (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val :=
          Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hjgt)
        have hEqNat : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
                      (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
          have := congrArg (· + 1) hVal
          rw [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1] at this
          exact this
        exact Fin.ext hEqNat

/-- Tropical value: Option Nat (none = ∞). -/
abbrev Trop := Option Nat

def tadd : Trop → Trop → Trop
  | some a, some b => some (a + b)
  | _, _ => none

def tmin : Trop → Trop → Trop
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- Finite weighted walk of exact length `l` and exact weight `w`. -/
inductive FinWalk {n : Nat} (T : Fin n → Fin n → Trop) : Fin n → Fin n → Nat → Nat → Prop where
  | nil (u : Fin n) : FinWalk T u u 0 0
  | cons {u v w : Fin n} {c l wt : Nat} :
      T u v = some c → FinWalk T v w l wt → FinWalk T u w (l + 1) (c + wt)

theorem FinWalk.append {n : Nat} {T : Fin n → Fin n → Trop}
    {u v w : Fin n} {l1 w1 l2 w2 : Nat}
    (p : FinWalk T u v l1 w1) (q : FinWalk T v w l2 w2) :
    FinWalk T u w (l1 + l2) (w1 + w2) := by
  induction p with
  | nil _ =>
    rw [Nat.zero_add, Nat.zero_add]
    exact q
  | @cons u1 v1 w1' c l wt he _ ih =>
    have h1 : l + 1 + l2 = (l + l2) + 1 := Nat.add_right_comm l 1 l2
    have h2 : c + wt + w2 = c + (wt + w2) := Nat.add_assoc c wt w2
    rw [h1, h2]
    exact FinWalk.cons he (ih q)

/-- Walk whose vertices ALL avoid `C`. -/
inductive AvoidsWalk {n : Nat} (T : Fin n → Fin n → Trop) (C : Fin n → Prop) :
    Fin n → Fin n → Nat → Nat → Prop where
  | nil {u : Fin n} : ¬ C u → AvoidsWalk T C u u 0 0
  | cons {u v w : Fin n} {c l wt : Nat} :
      ¬ C u → T u v = some c → AvoidsWalk T C v w l wt → AvoidsWalk T C u w (l + 1) (c + wt)

theorem AvoidsWalk.toFinWalk {n : Nat} {T : Fin n → Fin n → Trop} {C : Fin n → Prop}
    {u v : Fin n} {l w : Nat} (p : AvoidsWalk T C u v l w) : FinWalk T u v l w := by
  induction p with
  | nil _ => exact FinWalk.nil _
  | cons _ he _ ih => exact FinWalk.cons he ih

/-- Any FinWalk either visits some vertex in `C` or avoids `C` completely. -/
theorem FinWalk.visits_or_avoids {n : Nat} {T : Fin n → Fin n → Trop} (C : Fin n → Prop)
    {u v : Fin n} {l w : Nat} (p : FinWalk T u v l w) :
    (∃ (c : Fin n) (l1 w1 l2 w2 : Nat),
      C c ∧ FinWalk T u c l1 w1 ∧ FinWalk T c v l2 w2 ∧ l = l1 + l2 ∧ w = w1 + w2) ∨
    AvoidsWalk T C u v l w := by
  induction p with
  | nil u =>
    by_cases hC : C u
    · exact Or.inl ⟨u, 0, 0, 0, 0, hC, FinWalk.nil u, FinWalk.nil u, rfl, rfl⟩
    · exact Or.inr (AvoidsWalk.nil hC)
  | @cons u v' w' c l wt he rest ih =>
    by_cases hC : C u
    · exact Or.inl ⟨u, 0, 0, l + 1, c + wt, hC, FinWalk.nil u, FinWalk.cons he rest,
        (Nat.zero_add _).symm, (Nat.zero_add _).symm⟩
    · cases ih with
      | inl hVis =>
        rcases hVis with ⟨x, l1, w1, l2, w2, hxC, p1, p2, hl, hw⟩
        refine Or.inl ⟨x, l1 + 1, c + w1, l2, w2, hxC, FinWalk.cons he p1, p2, ?_, ?_⟩
        · rw [hl, Nat.add_right_comm]
        · rw [hw, Nat.add_assoc]
      | inr hAv =>
        exact Or.inr (AvoidsWalk.cons hC he hAv)

/-- Extract vertex sequence and subwalks from an AvoidsWalk. -/
theorem AvoidsWalk.exists_seq {n : Nat} {T : Fin n → Fin n → Trop} {C : Fin n → Prop}
    {u v : Fin n} {l w : Nat} (p : AvoidsWalk T C u v l w) :
    ∃ seq : Fin (l + 1) → Fin n,
      seq ⟨0, Nat.zero_lt_succ l⟩ = u ∧
      seq ⟨l, Nat.lt_succ_self l⟩ = v ∧
      (∀ i : Fin (l + 1), ¬ C (seq i)) ∧
      (∀ i j : Fin (l + 1), i.val ≤ j.val →
        ∃ wsub, wsub ≤ w ∧ AvoidsWalk T C (seq i) (seq j) (j.val - i.val) wsub) := by
  induction p with
  | @nil u hnu =>
    refine ⟨fun _ => u, rfl, rfl, fun _ => hnu, ?_⟩
    intro i j _
    have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    rw [hi0, hj0, Nat.sub_self]
    exact ⟨0, Nat.le_refl 0, AvoidsWalk.nil hnu⟩
  | @cons u v' w' c l wt hnu he rest ih =>
    rcases ih with ⟨seq, h0, hlast, hnotC, hsub⟩
    let seq' : Fin (l + 2) → Fin n := fun i =>
      if h : i.val = 0 then u else seq ⟨i.val - 1, sub1_lt h i.isLt⟩
    refine ⟨seq', by simp [seq'], ?_, ?_, ?_⟩
    · simp only [seq', dite_eq_right_of_eq_false, eq_false (Nat.succ_ne_zero l)]
      exact hlast
    · intro i
      simp only [seq']
      split
      · exact hnu
      · exact hnotC _
    · intro i j hij
      by_cases hi : i.val = 0
      · by_cases hj : j.val = 0
        · simp only [seq', dite_eq_left_of_eq_true, eq_true hi, eq_true hj]
          rw [hi, hj, Nat.sub_self]
          exact ⟨0, Nat.zero_le _, AvoidsWalk.nil hnu⟩
        · simp only [seq', dite_eq_left_of_eq_true, dite_eq_right_of_eq_false, eq_true hi, eq_false hj]
          let j' : Fin (l + 1) := ⟨j.val - 1, sub1_lt hj j.isLt⟩
          rcases hsub ⟨0, Nat.zero_lt_succ l⟩ j' (Nat.zero_le _) with ⟨ws, hws, hwalk⟩
          rw [h0, Nat.sub_zero] at hwalk
          have hlen : j.val - i.val = j'.val + 1 := by
            rw [hi, Nat.sub_zero]
            exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)).symm
          rw [hlen]
          exact ⟨c + ws, Nat.add_le_add_left hws c, AvoidsWalk.cons hnu he hwalk⟩
      · have hj : j.val ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hi) hij)
        simp only [seq', dite_eq_right_of_eq_false, eq_false hi, eq_false hj]
        let i' : Fin (l + 1) := ⟨i.val - 1, sub1_lt hi i.isLt⟩
        let j' : Fin (l + 1) := ⟨j.val - 1, sub1_lt hj j.isLt⟩
        have hij' : i'.val ≤ j'.val := Nat.sub_le_sub_right hij 1
        rcases hsub i' j' hij' with ⟨ws, hws, hwalk⟩
        have hdiff : j.val - i.val = j'.val - i'.val := sub_sub1 hi hj
        rw [hdiff]
        exact ⟨ws, Nat.le_trans hws (Nat.le_add_left wt c), hwalk⟩

/-- Any AvoidsWalk of length >= r (where |¬C| <= r) contains a positive-length avoiding cycle
    of weight <= total weight. -/
theorem AvoidsWalk.exists_cycle_of_len_ge {n r : Nat} {T : Fin n → Fin n → Trop} {C : Fin n → Prop}
    (idx : Fin n → Fin r)
    (hInj : ∀ x y, ¬ C x → ¬ C y → idx x = idx y → x = y)
    {u v : Fin n} {l w : Nat} (p : AvoidsWalk T C u v l w) (hl : r ≤ l) :
    ∃ (x : Fin n) (lc wc : Nat), 1 ≤ lc ∧ wc ≤ w ∧ AvoidsWalk T C x x lc wc := by
  rcases p.exists_seq with ⟨seq, _, _, hnotC, hsub⟩
  let f : Fin (r + 1) → Fin r := fun i => idx (seq ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hl)⟩)
  rcases pigeonhole_fin r f with ⟨i, j, hij, hEq⟩
  let i' : Fin (l + 1) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hl)⟩
  let j' : Fin (l + 1) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ hl)⟩
  have hSeqEq : seq i' = seq j' := hInj (seq i') (seq j') (hnotC i') (hnotC j') hEq
  rcases hsub i' j' (Nat.le_of_lt hij) with ⟨ws, hws, hwalk⟩
  rw [← hSeqEq] at hwalk
  exact ⟨seq i', j'.val - i'.val, ws, Nat.sub_pos_of_lt hij, hws, hwalk⟩

/-- Zero-weight avoiding walk has length < r (i.e. l + 1 <= r) when there is no zero-weight avoiding cycle. -/
theorem avoids_C_zero_walk_len_lt {n r : Nat} {T : Fin n → Fin n → Trop} {C : Fin n → Prop}
    (idx : Fin n → Fin r)
    (hInj : ∀ x y, ¬ C x → ¬ C y → idx x = idx y → x = y)
    (hNoZeroCyc : ∀ x lc, 1 ≤ lc → ¬ AvoidsWalk T C x x lc 0)
    {u v : Fin n} {l : Nat} (p : AvoidsWalk T C u v l 0) :
    l + 1 ≤ r := by
  by_cases h : l + 1 ≤ r
  · exact h
  · have hl : r ≤ l := Nat.le_of_lt_succ (Nat.lt_of_not_le h)
    rcases p.exists_cycle_of_len_ge idx hInj hl with ⟨x, lc, wc, hlc, hwc, hcyc⟩
    have hwc0 : wc = 0 := Nat.eq_zero_of_le_zero hwc
    rw [hwc0] at hcyc
    exact absurd hcyc (hNoZeroCyc x lc hlc)

/-- Split any AvoidsWalk at its first positive-weight edge. -/
theorem AvoidsWalk.split_first_pos {n : Nat} {T : Fin n → Fin n → Trop} {C : Fin n → Prop}
    {u v : Fin n} {l w : Nat} (p : AvoidsWalk T C u v l w) :
    w = 0 ∨
    ∃ (x y : Fin n) (l1 c l2 w2 : Nat),
      AvoidsWalk T C u x l1 0 ∧ 1 ≤ c ∧ T x y = some c ∧
      AvoidsWalk T C y v l2 w2 ∧ l = l1 + 1 + l2 ∧ w = c + w2 := by
  induction p with
  | nil _ => exact Or.inl rfl
  | @cons u v' w' c l wt hnu he rest ih =>
    by_cases hc : c = 0
    · cases ih with
      | inl hwt0 =>
        exact Or.inl (by rw [hc, hwt0])
      | inr hSplit =>
        rcases hSplit with ⟨x, y, l1, c', l2, w2, p1, hc', hxy, p2, hl, hw⟩
        refine Or.inr ⟨x, y, l1 + 1, c', l2, w2, ?_, hc', hxy, p2, ?_, ?_⟩
        · have he0 : T u v' = some 0 := hc ▸ he
          exact AvoidsWalk.cons hnu he0 p1
        · rw [hl, Nat.add_right_comm, Nat.add_right_comm]
        · rw [hc, Nat.zero_add, hw]
    · refine Or.inr ⟨u, v', 0, c, l, wt, AvoidsWalk.nil hnu, Nat.pos_of_ne_zero hc, he, rest, ?_, rfl⟩
      rw [Nat.zero_add, Nat.add_comm]

/-- Graph-level avoiding-walk weight bound:
    If |¬C| <= r and no positive-length zero-weight cycle avoids C,
    then every avoiding walk of length L and weight W satisfies L + 1 <= r * (W + 1). -/
theorem avoids_C_walk_weight_ge {n r : Nat} {T : Fin n → Fin n → Trop} {C : Fin n → Prop}
    (idx : Fin n → Fin r)
    (hInj : ∀ x y, ¬ C x → ¬ C y → idx x = idx y → x = y)
    (hNoZeroCyc : ∀ x lc, 1 ≤ lc → ¬ AvoidsWalk T C x x lc 0) :
    ∀ (W : Nat) {u v : Fin n} {L : Nat}, AvoidsWalk T C u v L W → L + 1 ≤ r * (W + 1) := by
  intro W
  refine Nat.strongRecOn (motive := fun W => ∀ {u v : Fin n} {L : Nat}, AvoidsWalk T C u v L W → L + 1 ≤ r * (W + 1)) W ?_
  intro W ih u v L p
  cases p.split_first_pos with
  | inl hW0 =>
    rw [hW0, Nat.zero_add, Nat.mul_one]
    exact avoids_C_zero_walk_len_lt idx hInj hNoZeroCyc (hW0 ▸ p)
  | inr hSplit =>
    rcases hSplit with ⟨x, y, l1, c, l2, w2, p1, hc, _, p2, hL, hW⟩
    have h1 : l1 + 1 ≤ r := avoids_C_zero_walk_len_lt idx hInj hNoZeroCyc p1
    have hw2_lt : w2 < W := by
      rw [hW]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self w2) (Nat.add_comm c w2 ▸ Nat.add_le_add_left hc w2)
    have h2 : l2 + 1 ≤ r * (w2 + 1) := ih w2 hw2_lt p2
    have hL1 : L + 1 = (l1 + 1) + (l2 + 1) := by
      rw [hL, Nat.add_assoc]
    have hW1 : w2 + 2 ≤ W + 1 := by
      rw [hW]
      have : w2 + 1 ≤ c + w2 := Nat.add_comm c w2 ▸ Nat.add_le_add_left hc w2
      exact Nat.succ_le_succ this
    calc
      L + 1 = (l1 + 1) + (l2 + 1) := hL1
      _ ≤ r + r * (w2 + 1) := Nat.add_le_add h1 h2
      _ = r * (w2 + 1) + r := Nat.add_comm _ _
      _ = r * (w2 + 2) := (Nat.mul_succ r (w2 + 1)).symm
      _ ≤ r * (W + 1) := Nat.mul_le_mul_left r hW1

/-- Helper arithmetic: a >= 1, d >= 1 => a^2 + 1 + 2d <= (a + d)^2. -/
theorem sq_gap_helper (a d : Nat) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    a * a + 1 + 2 * d ≤ (a + d) * (a + d) := by
  have hexp : (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm d a, Nat.two_mul, ← Nat.add_assoc, ← Nat.add_assoc]
  rw [hexp]
  have h1d : 1 ≤ d * d := Nat.mul_le_mul hd hd
  have h2d : 2 * d ≤ 2 * (a * d) :=
    Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul d).symm) (Nat.mul_le_mul_right d ha))
  calc
    a * a + 1 + 2 * d = a * a + (2 * d + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 (2 * d)]
    _ ≤ a * a + (2 * (a * d) + d * d) := Nat.add_le_add_left (Nat.add_le_add h2d h1d) (a * a)
    _ = a * a + 2 * (a * d) + d * d := (Nat.add_assoc _ _ _).symm

/-- Arithmetic gap for proper critical SCC (1 <= k <= n - 1, n >= 3):
    upper-path threshold 2*(n-k) + gamma(C) <= (n-1)^2. -/
theorem proper_scc_upper_arith (n k : Nat) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (if k = 1 then 2 * (n - 1) else (k - 1) * (k - 1) + 1 + 2 * (n - k)) ≤ (n - 1) * (n - 1) := by
  by_cases h1 : k = 1
  · simp only [ite_eq_left_of_eq_true, eq_true h1]
    have h2 : 2 ≤ n - 1 := Nat.le_sub_of_add_le hn
    exact Nat.mul_le_mul_right (n - 1) h2
  · simp only [ite_eq_right_of_eq_false, eq_false h1]
    have hk2 : 2 ≤ k := by
      cases k with
      | zero => exact absurd hk1 (Nat.not_le_of_lt Nat.zero_lt_one)
      | succ k' =>
        cases k' with
        | zero => exact absurd rfl h1
        | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    have ha : 1 ≤ k - 1 := Nat.le_sub_of_add_le hk2
    have hkn_lt : k < n := Nat.lt_of_le_of_lt hkn (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Nat.zero_lt_one)
    have hd : 1 ≤ n - k := Nat.sub_pos_of_lt hkn_lt
    have hsum : (k - 1) + (n - k) = n - 1 := by
      have hkn' : k ≤ n := Nat.le_of_lt hkn_lt
      have h1' : k - 1 + (n - k) + 1 = n := by
        rw [Nat.add_right_comm, Nat.sub_add_cancel hk1, Nat.add_sub_of_le hkn']
      have h2' : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hn)
      exact Nat.add_right_cancel (h1'.trans h2'.symm)
    rw [← hsum]
    exact sq_gap_helper (k - 1) (n - k) ha hd

/-- Graph-level convergence at t = (n-1)^2 for proper critical SCC (1 <= |C| = k <= n - 1, n >= 3). -/
theorem proper_scc_converged_at_sq
    {n k : Nat} {T : Fin n → Fin n → Trop} {C : Fin n → Prop}
    (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (idx : Fin n → Fin (n - k))
    (hInj : ∀ x y, ¬ C x → ¬ C y → idx x = idx y → x = y)
    (hNoZeroCyc : ∀ x lc, 1 ≤ lc → ¬ AvoidsWalk T C x x lc 0)
    (hReach : Fin n → Trop)
    (hReachSound : ∀ c v l w, C c → FinWalk T c v l w →
      match hReach v with
      | none => False
      | some D => D ≤ w)
    (hReachBound : ∀ v D, hReach v = some D → D ≤ n - k)
    (hNoUnreachCyc : ∀ v x lc wc l2 w2,
      hReach v = none → 1 ≤ lc →
      AvoidsWalk T C x x lc wc → FinWalk T x v l2 w2 → False)
    (hUpper : ∀ u v D, hReach v = some D → FinWalk T u v ((n - 1) * (n - 1)) D) :
    (∀ u v D, hReach v = some D →
      FinWalk T u v ((n - 1) * (n - 1)) D ∧
      ∀ W, FinWalk T u v ((n - 1) * (n - 1)) W → D ≤ W) ∧
    (∀ u v, hReach v = none → ∀ W, ¬ FinWalk T u v ((n - 1) * (n - 1)) W) := by
  have hr_le : n - k ≤ n - 1 := Nat.sub_le_sub_left hk1 n
  have hr_le_sq : n - k ≤ (n - 1) * (n - 1) := by
    have h2n : 2 ≤ n := Nat.le_trans (Nat.le_succ 2) hn
    have h1 : 1 ≤ n - 1 := Nat.le_sub_of_add_le h2n
    exact Nat.le_trans hr_le (Nat.le_trans (Nat.le_of_eq (Nat.mul_one (n - 1)).symm) (Nat.mul_le_mul_left (n - 1) h1))
  constructor
  · intro u v D hRv
    refine ⟨hUpper u v D hRv, ?_⟩
    intro W hWalk
    cases hWalk.visits_or_avoids C with
    | inl hVis =>
      rcases hVis with ⟨c, l1, w1, l2, w2, hcC, _, p2, _, hw⟩
      have hDle : D ≤ w2 := by
        have hs := hReachSound c v l2 w2 hcC p2
        rw [hRv] at hs
        exact hs
      rw [hw]
      exact Nat.le_trans hDle (Nat.le_add_left w2 w1)
    | inr hAv =>
      by_cases hDW : D ≤ W
      · exact hDW
      · exfalso
        have hWlt : W < D := Nat.lt_of_not_le hDW
        have hDr : D ≤ n - k := hReachBound v D hRv
        have hW1 : W + 1 ≤ n - 1 := Nat.le_trans (Nat.succ_le_of_lt hWlt) (Nat.le_trans hDr hr_le)
        have hBound : (n - 1) * (n - 1) + 1 ≤ (n - k) * (W + 1) :=
          avoids_C_walk_weight_ge idx hInj hNoZeroCyc W hAv
        have hProd : (n - k) * (W + 1) ≤ (n - 1) * (n - 1) :=
          Nat.mul_le_mul hr_le hW1
        exact Nat.not_lt_of_ge (Nat.le_trans hBound hProd) (Nat.lt_succ_self _)
  · intro u v hRv W hWalk
    cases hWalk.visits_or_avoids C with
    | inl hVis =>
      rcases hVis with ⟨c, _, _, l2, w2, hcC, _, p2, _, _⟩
      have hs := hReachSound c v l2 w2 hcC p2
      rw [hRv] at hs
      exact hs
    | inr hAv =>
      rcases hAv.exists_seq with ⟨seq, _, hlast, hnotC, hsub⟩
      let f : Fin (n - k + 1) → Fin (n - k) :=
        fun i => idx (seq ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hr_le_sq)⟩)
      rcases pigeonhole_fin (n - k) f with ⟨i, j, hij, hEq⟩
      let i' : Fin ((n - 1) * (n - 1) + 1) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hr_le_sq)⟩
      let j' : Fin ((n - 1) * (n - 1) + 1) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ hr_le_sq)⟩
      let endIdx : Fin ((n - 1) * (n - 1) + 1) := ⟨(n - 1) * (n - 1), Nat.lt_succ_self _⟩
      have hSeqEq : seq i' = seq j' := hInj (seq i') (seq j') (hnotC i') (hnotC j') hEq
      rcases hsub i' j' (Nat.le_of_lt hij) with ⟨wc, _, hcyc⟩
      rw [← hSeqEq] at hcyc
      rcases hsub i' endIdx (Nat.le_of_lt_succ i'.isLt) with ⟨w2, _, htail⟩
      rw [hlast] at htail
      exact hNoUnreachCyc v (seq i') (j'.val - i'.val) wc (endIdx.val - i'.val) w2
        hRv (Nat.sub_pos_of_lt hij) hcyc htail.toFinWalk

/-! ### Part 3: Exact n = 2 classification (6 extremals over {0, 1, ∞}) -/

def Mat2 := Fin 2 → Fin 2 → Trop

def W2_a1 : Mat2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => some 1 | 0, 1 => some 0 | 1, 0 => some 0 | _, _ => some 0

def W2_aInf : Mat2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => none   | 0, 1 => some 0 | 1, 0 => some 0 | _, _ => some 0

def W2_b1 : Mat2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => some 0 | 0, 1 => some 0 | 1, 0 => some 0 | _, _ => some 1

def W2_bInf : Mat2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => some 0 | 0, 1 => some 0 | 1, 0 => some 0 | _, _ => none

def Ext2_C1_a : Mat2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => some 0 | 0, 1 => some 1 | 1, 0 => some 0 | _, _ => none

def Ext2_C1_b : Mat2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => none   | 0, 1 => some 0 | 1, 0 => some 1 | _, _ => some 0

theorem six_ext2_distinct :
    W2_a1 ≠ W2_aInf ∧ W2_a1 ≠ W2_b1 ∧ W2_a1 ≠ W2_bInf ∧ W2_a1 ≠ Ext2_C1_a ∧ W2_a1 ≠ Ext2_C1_b ∧
    W2_aInf ≠ W2_b1 ∧ W2_aInf ≠ W2_bInf ∧ W2_aInf ≠ Ext2_C1_a ∧ W2_aInf ≠ Ext2_C1_b ∧
    W2_b1 ≠ W2_bInf ∧ W2_b1 ≠ Ext2_C1_a ∧ W2_b1 ≠ Ext2_C1_b ∧
    W2_bInf ≠ Ext2_C1_a ∧ W2_bInf ≠ Ext2_C1_b ∧
    Ext2_C1_a ≠ Ext2_C1_b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨1, by decide⟩) ⟨1, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)

def stepVec2 (T : Mat2) (v : Fin 2 → Trop) : Fin 2 → Trop :=
  fun j => tmin (tadd (v ⟨0, by decide⟩) (T ⟨0, by decide⟩ j))
                (tadd (v ⟨1, by decide⟩) (T ⟨1, by decide⟩ j))

def kstar_C1_a : Fin 2 → Trop := fun j => if j.val = 0 then some 0 else some 1
def init_C1_a  : Fin 2 → Trop := fun j => if j.val = 0 then some 1 else some 0

theorem Ext2_C1_not_conv_1 : stepVec2 Ext2_C1_a init_C1_a ≠ kstar_C1_a := by
  intro h
  have h1 := congrFun h ⟨1, by decide⟩
  exact absurd h1 (by decide)

theorem Ext2_C1_conv_2 : ∀ (v : Fin 2 → Trop),
    (v ⟨0, by decide⟩ = some 0 ∨ v ⟨1, by decide⟩ = some 0) →
    stepVec2 Ext2_C1_a (stepVec2 Ext2_C1_a v) = kstar_C1_a := by
  intro v hv
  have hstep0 : stepVec2 Ext2_C1_a v ⟨0, by decide⟩ = some 0 := by
    dsimp only [stepVec2, Ext2_C1_a]
    cases hv with
    | inl h0 =>
      rw [h0]
      cases v ⟨1, by decide⟩ <;> rfl
    | inr h1 =>
      rw [h1]
      cases v ⟨0, by decide⟩ <;> simp [tmin, tadd]
  funext j
  cases j with
  | mk jv hj =>
    cases jv with
    | zero =>
      change tmin (tadd (stepVec2 Ext2_C1_a v ⟨0, by decide⟩) (some 0))
                  (tadd (stepVec2 Ext2_C1_a v ⟨1, by decide⟩) (some 0)) = some 0
      rw [hstep0]
      cases stepVec2 Ext2_C1_a v ⟨1, by decide⟩ <;> rfl
    | succ jv' =>
      cases jv' with
      | zero =>
        change tmin (tadd (stepVec2 Ext2_C1_a v ⟨0, by decide⟩) (some 1))
                    (tadd (stepVec2 Ext2_C1_a v ⟨1, by decide⟩) none) = some 1
        rw [hstep0]
        cases stepVec2 Ext2_C1_a v ⟨1, by decide⟩ <;> rfl
      | succ k =>
        exact absurd hj (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))

#print axioms avoids_C_walk_weight_ge
#print axioms proper_scc_upper_arith
#print axioms proper_scc_converged_at_sq
#print axioms six_ext2_distinct
#print axioms Ext2_C1_not_conv_1
#print axioms Ext2_C1_conv_2

end WielandtProperSCC
