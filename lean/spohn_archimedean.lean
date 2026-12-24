/-
AlpLab
Archimedean characterization of finite-time convergence for Spohn ranking kernels:
  1. The two-way theorem `global_finite_conv_iff_arch` over `NonnegOrderedMonoid R` and `NonnegArch R`
     (no Mathlib, no `omega`, no `sorryAx`, no external `ε`-gap hypothesis).
  2. Equivalence of pointwise and uniform finite-time convergence (`global_finite_conv_iff_uniform`).
  3. Concrete `NonnegArch` instances: `Nat` and `QNonneg` (ℚ≥0).
  4. A 2×2 non-Archimedean counterexample showing that the Archimedean axiom is needed
     (`LexNat := Nat × Nat`, `T_nonarch`: satisfies all three conditions but `¬ GlobalFiniteConv T_nonarch`).
-/

set_option warn.classDefReducibility false

namespace SpohnArch

-- ============================================================================
-- Part 1: Algebraic Hierarchy (NonnegOrderedMonoid & NonnegArch)
-- ============================================================================

class NonnegOrderedMonoid (R : Type) where
  zero            : R
  add             : R → R → R
  le              : R → R → Prop
  decLe           : DecidableRel le
  decEq           : DecidableEq R
  zero_add        : ∀ a, add zero a = a
  add_zero        : ∀ a, add a zero = a
  add_assoc       : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm        : ∀ a b, add a b = add b a
  le_refl         : ∀ a, le a a
  le_trans        : ∀ a b c, le a b → le b c → le a c
  le_antisymm     : ∀ a b, le a b → le b a → a = b
  le_total        : ∀ a b, le a b ∨ le b a
  zero_le         : ∀ a, le zero a
  add_le_add_left : ∀ c a b, le a b → le (add c a) (add c b)

attribute [instance] NonnegOrderedMonoid.decLe NonnegOrderedMonoid.decEq

def nsmulR {R : Type} [NonnegOrderedMonoid R] : Nat → R → R
  | 0, _     => NonnegOrderedMonoid.zero
  | k + 1, a => NonnegOrderedMonoid.add a (nsmulR k a)

class NonnegArch (R : Type) extends NonnegOrderedMonoid R where
  arch : ∀ ε M : R, ε ≠ NonnegOrderedMonoid.zero → ∃ k : Nat, NonnegOrderedMonoid.le M (nsmulR k ε)

section OrderedMonoidTheory
variable {R : Type} [NonnegOrderedMonoid R]
open NonnegOrderedMonoid

theorem add_le_add_right (c a b : R) (h : le a b) : le (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left c a b h

theorem add_le_add {a b c d : R} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) :=
  le_trans _ _ _ (add_le_add_right c a b h1) (add_le_add_left b c d h2)

theorem le_add_right (a b : R) : le a (add a b) := by
  have h := add_le_add_left a zero b (zero_le b)
  rw [add_zero] at h
  exact h

theorem le_add_left (a b : R) : le b (add a b) := by
  rw [add_comm]
  exact le_add_right b a

theorem add_eq_zero_iff {a b : R} : add a b = zero ↔ a = zero ∧ b = zero := by
  constructor
  · intro h
    have ha : a = zero := by
      have h1 : le a zero := by
        have h2 := le_add_right a b
        rw [h] at h2
        exact h2
      exact le_antisymm a zero h1 (zero_le a)
    have hb : b = zero := by
      have h1 : le b zero := by
        have h2 := le_add_left a b
        rw [h] at h2
        exact h2
      exact le_antisymm b zero h1 (zero_le b)
    exact ⟨ha, hb⟩
  · intro ⟨ha, hb⟩
    rw [ha, hb, zero_add]

def minR (a b : R) : R := if le a b then a else b
def maxR (a b : R) : R := if le a b then b else a

theorem minR_le_left (a b : R) : le (minR a b) a := by
  unfold minR
  split
  · exact le_refl a
  · rename_i h
    cases le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

theorem minR_le_right (a b : R) : le (minR a b) b := by
  unfold minR
  split
  · assumption
  · exact le_refl b

theorem maxR_ge_left (a b : R) : le a (maxR a b) := by
  unfold maxR
  split
  · assumption
  · exact le_refl a

theorem maxR_ge_right (a b : R) : le b (maxR a b) := by
  unfold maxR
  split
  · exact le_refl b
  · rename_i h
    cases le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

-- ============================================================================
-- Part 2: Tropical Algebra (TVal R := Option R), finMin, tIter, Walks, dist
-- ============================================================================

abbrev TVal (R : Type) := Option R

def tAdd : TVal R → TVal R → TVal R
  | some a, some b => some (add a b)
  | _, _           => none

def tMin : TVal R → TVal R → TVal R
  | none, y        => y
  | x, none        => x
  | some a, some b => some (minR a b)

def tLe : TVal R → TVal R → Prop
  | _, none        => True
  | none, some _   => False
  | some a, some b => le a b

theorem tLe_refl (x : TVal R) : tLe x x := by
  cases x with
  | none => trivial
  | some a => exact le_refl a

theorem tLe_trans {x y z : TVal R} (h1 : tLe x y) (h2 : tLe y z) : tLe x z := by
  cases x <;> cases y <;> cases z
  all_goals first | trivial | exact False.elim h1 | exact False.elim h2 | exact le_trans _ _ _ h1 h2

theorem tLe_antisymm {x y : TVal R} (h1 : tLe x y) (h2 : tLe y x) : x = y := by
  cases x <;> cases y
  all_goals first | rfl | exact False.elim h1 | exact False.elim h2 | exact congrArg some (le_antisymm _ _ h1 h2)

theorem tMin_le_left (x y : TVal R) : tLe (tMin x y) x := by
  cases x <;> cases y
  · trivial
  · trivial
  · exact le_refl _
  · exact minR_le_left _ _

theorem tMin_le_right (x y : TVal R) : tLe (tMin x y) y := by
  cases x <;> cases y
  · trivial
  · exact le_refl _
  · trivial
  · exact minR_le_right _ _

theorem le_tMin {z x y : TVal R} (hx : tLe z x) (hy : tLe z y) : tLe z (tMin x y) := by
  cases x <;> cases y
  · exact hx
  · exact hy
  · exact hx
  · cases z with
    | none => exact hx
    | some c =>
      show le c (minR _ _)
      unfold minR
      split
      · exact hx
      · exact hy

theorem tMin_eq_left_or_right (x y : TVal R) : tMin x y = x ∨ tMin x y = y := by
  cases x <;> cases y
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · show some (minR _ _) = some _ ∨ some (minR _ _) = some _
    unfold minR
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem tAdd_zero_left (x : TVal R) : tAdd (some zero) x = x := by
  cases x with
  | none => rfl
  | some a => exact congrArg some (zero_add a)

theorem tAdd_zero_right (x : TVal R) : tAdd x (some zero) = x := by
  cases x with
  | none => rfl
  | some a => exact congrArg some (add_zero a)

theorem tAdd_le_tAdd {x1 y1 x2 y2 : TVal R} (h1 : tLe x1 y1) (h2 : tLe x2 y2) :
    tLe (tAdd x1 x2) (tAdd y1 y2) := by
  cases x1 <;> cases y1 <;> cases x2 <;> cases y2
  all_goals first | trivial | exact False.elim h1 | exact False.elim h2 | exact add_le_add h1 h2

theorem zero_tLe (x : TVal R) : tLe (some zero) x := by
  cases x with
  | none => trivial
  | some a => exact zero_le a

-- Finite minimum over Fin n
def finMinAux {n : Nat} (f : Fin n → TVal R) : (m : Nat) → m ≤ n → TVal R
  | 0, _      => none
  | m + 1, hm => tMin (finMinAux f m (Nat.le_of_succ_le hm)) (f ⟨m, hm⟩)

def finMin {n : Nat} (f : Fin n → TVal R) : TVal R :=
  finMinAux f n (Nat.le_refl n)

theorem finMinAux_le {n : Nat} (f : Fin n → TVal R) :
    ∀ (m : Nat) (hm : m ≤ n) (i : Fin n), i.val < m → tLe (finMinAux f m hm) (f i)
  | 0, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | m + 1, hm, i, hi => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt =>
      exact tLe_trans (tMin_le_left _ _) (finMinAux_le f m (Nat.le_of_succ_le hm) i hlt)
    | inr heq =>
      have hfi : i = ⟨m, hm⟩ := Fin.ext heq
      rw [hfi]
      exact tMin_le_right _ _

theorem finMin_le {n : Nat} (f : Fin n → TVal R) (i : Fin n) :
    tLe (finMin f) (f i) :=
  finMinAux_le f n (Nat.le_refl n) i i.isLt

theorem le_finMinAux {n : Nat} {f : Fin n → TVal R} {z : TVal R} :
    ∀ (m : Nat) (hm : m ≤ n), (∀ i : Fin n, i.val < m → tLe z (f i)) → tLe z (finMinAux f m hm)
  | 0, _, _ => trivial
  | m + 1, hm, h =>
    le_tMin
      (le_finMinAux m (Nat.le_of_succ_le hm) (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h ⟨m, hm⟩ (Nat.lt_succ_self m))

theorem le_finMin {n : Nat} {f : Fin n → TVal R} {z : TVal R}
    (h : ∀ i : Fin n, tLe z (f i)) : tLe z (finMin f) :=
  le_finMinAux n (Nat.le_refl n) (fun i _ => h i)

theorem finMinAux_eq_some_exists {n : Nat} {f : Fin n → TVal R} {w : R} :
    ∀ (m : Nat) (hm : m ≤ n), finMinAux f m hm = some w → ∃ i : Fin n, i.val < m ∧ f i = some w
  | 0, _, h => by cases h
  | m + 1, hm, h => by
    cases tMin_eq_left_or_right (finMinAux f m (Nat.le_of_succ_le hm)) (f ⟨m, hm⟩) with
    | inl hl =>
      have h' : finMinAux f m (Nat.le_of_succ_le hm) = some w := by
        rw [← hl]; exact h
      rcases finMinAux_eq_some_exists m (Nat.le_of_succ_le hm) h' with ⟨i, hi, hfi⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
    | inr hr =>
      have h' : f ⟨m, hm⟩ = some w := by
        rw [← hr]; exact h
      exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, h'⟩

theorem finMin_eq_some_exists {n : Nat} {f : Fin n → TVal R} {w : R}
    (h : finMin f = some w) : ∃ i : Fin n, f i = some w := by
  rcases finMinAux_eq_some_exists n (Nat.le_refl n) h with ⟨i, _, hfi⟩
  exact ⟨i, hfi⟩

-- Tropical dynamics
def tVecMul {n : Nat} (T : Fin n → Fin n → TVal R) (κ : Fin n → TVal R) (v : Fin n) : TVal R :=
  finMin (fun u : Fin n => tAdd (κ u) (T u v))

def tIter {n : Nat} (T : Fin n → Fin n → TVal R) (κ : Fin n → TVal R) : Nat → Fin n → TVal R
  | 0     => κ
  | t + 1 => tVecMul T (tIter T κ t)

theorem tIter_add {n : Nat} (T : Fin n → Fin n → TVal R) (κ : Fin n → TVal R) (s t : Nat) :
    tIter T (tIter T κ s) t = tIter T κ (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show tVecMul T (tIter T (tIter T κ s) t) = tVecMul T (tIter T κ (s + t))
    rw [ih]

def IsRanking {n : Nat} (κ : Fin n → TVal R) : Prop :=
  ∃ u : Fin n, κ u = some zero

def pointPrior {n : Nat} (c : Fin n) : Fin n → TVal R :=
  fun u => if u = c then some zero else none

theorem pointPrior_isRanking {n : Nat} (c : Fin n) : IsRanking (R := R) (pointPrior c) :=
  ⟨c, by simp [pointPrior]⟩

def IsSpohnKernel {n : Nat} (T : Fin n → Fin n → TVal R) : Prop :=
  ∀ u : Fin n, ∃ v : Fin n, T u v = some zero

def GlobalFiniteConv {n : Nat} (T : Fin n → Fin n → TVal R) : Prop :=
  ∃ κstar : Fin n → TVal R, IsRanking κstar ∧
    ∀ κ, IsRanking κ → ∃ t0 : Nat, ∀ t, t0 ≤ t → tIter T κ t = κstar

def GlobalFiniteConvUniform {n : Nat} (T : Fin n → Fin n → TVal R) : Prop :=
  ∃ κstar : Fin n → TVal R, IsRanking κstar ∧
    ∃ t0 : Nat, ∀ κ, IsRanking κ → ∀ t, t0 ≤ t → tIter T κ t = κstar

-- Finite-edge Walks
inductive Walk {n : Nat} (T : Fin n → Fin n → TVal R) : Fin n → Fin n → Type where
  | nil  (v : Fin n) : Walk T v v
  | cons {u v w : Fin n} (r : R) (he : T u v = some r) (rest : Walk T v w) : Walk T u w

def Walk.len {n : Nat} {T : Fin n → Fin n → TVal R} {u v : Fin n} : Walk T u v → Nat
  | .nil _        => 0
  | .cons _ _ rest => rest.len + 1

def Walk.weight {n : Nat} {T : Fin n → Fin n → TVal R} {u v : Fin n} : Walk T u v → R
  | .nil _         => zero
  | .cons r _ rest => add r rest.weight

def Walk.append {n : Nat} {T : Fin n → Fin n → TVal R} {u v w : Fin n} :
    Walk T u v → Walk T v w → Walk T u w
  | .nil _, q        => q
  | .cons r he rest, q => .cons r he (rest.append q)

omit [NonnegOrderedMonoid R] in
theorem Walk.len_append {n : Nat} {T : Fin n → Fin n → TVal R} {u v w : Fin n}
    (p : Walk T u v) (q : Walk T v w) : (p.append q).len = p.len + q.len := by
  induction p with
  | nil _ => simp [Walk.append, Walk.len]
  | cons _ _ _ ih =>
    show (Walk.append _ q).len + 1 = (_ + 1) + q.len
    rw [ih q, Nat.add_right_comm]

theorem Walk.weight_append {n : Nat} {T : Fin n → Fin n → TVal R} {u v w : Fin n}
    (p : Walk T u v) (q : Walk T v w) : (p.append q).weight = add p.weight q.weight := by
  induction p with
  | nil _ =>
    show q.weight = add zero q.weight
    exact (zero_add q.weight).symm
  | cons r _ _ ih =>
    show add r (Walk.append _ q).weight = add (add r _) q.weight
    rw [ih q, add_assoc]

def Walk.repeat {n : Nat} {T : Fin n → Fin n → TVal R} {u : Fin n} (cyc : Walk T u u) :
    Nat → Walk T u u
  | 0     => .nil u
  | k + 1 => cyc.append (cyc.repeat k)

omit [NonnegOrderedMonoid R] in
theorem Walk.len_repeat {n : Nat} {T : Fin n → Fin n → TVal R} {u : Fin n}
    (cyc : Walk T u u) (k : Nat) : (cyc.repeat k).len = k * cyc.len := by
  induction k with
  | zero => simp [Walk.repeat, Walk.len]
  | succ k ih =>
    rw [Walk.repeat, Walk.len_append, ih, Nat.succ_mul, Nat.add_comm]

def Walk.hasVert {n : Nat} {T : Fin n → Fin n → TVal R} {u v : Fin n} (x : Fin n) :
    Walk T u v → Prop
  | .nil y        => x = y
  | .cons _ _ rest => x = u ∨ rest.hasVert x

omit [NonnegOrderedMonoid R] in
theorem Walk.hasVert_start {n : Nat} {T : Fin n → Fin n → TVal R} {u v : Fin n} (p : Walk T u v) :
    p.hasVert u := by
  cases p with
  | nil _ => rfl
  | cons _ _ _ => exact Or.inl rfl

omit [NonnegOrderedMonoid R] in
theorem Walk.hasVert_append {n : Nat} {T : Fin n → Fin n → TVal R} {u v w : Fin n}
    (p : Walk T u v) (q : Walk T v w) (x : Fin n) :
    (p.append q).hasVert x ↔ p.hasVert x ∨ q.hasVert x := by
  induction p with
  | nil _ =>
    constructor
    · intro h; exact Or.inr h
    · intro h
      cases h with
      | inl hx => rw [hx]; exact q.hasVert_start
      | inr hq => exact hq
  | cons _ _ _ ih =>
    constructor
    · intro h
      cases h with
      | inl hx => exact Or.inl (Or.inl hx)
      | inr hr =>
        cases (ih q).mp hr with
        | inl hp => exact Or.inl (Or.inr hp)
        | inr hq => exact Or.inr hq
    · intro h
      cases h with
      | inl hp =>
        cases hp with
        | inl hx => exact Or.inl hx
        | inr hr => exact Or.inr ((ih q).mpr (Or.inl hr))
      | inr hq => exact Or.inr ((ih q).mpr (Or.inr hq))

def Walk.getVert {n : Nat} {T : Fin n → Fin n → TVal R} {u v : Fin n} :
    (p : Walk T u v) → Fin (p.len + 1) → Fin n
  | .nil x, _                    => x
  | .cons (u := u) _ _ _, ⟨0, _⟩ => u
  | .cons _ _ rest, ⟨i + 1, hi⟩  => rest.getVert ⟨i, Nat.lt_of_succ_lt_succ hi⟩

omit [NonnegOrderedMonoid R] in
theorem Walk.getVert_irrel {n : Nat} {T : Fin n → Fin n → TVal R} {u v : Fin n}
    (p : Walk T u v) {i j : Fin (p.len + 1)} (h : i.val = j.val) :
    p.getVert i = p.getVert j :=
  congrArg p.getVert (Fin.ext h)

theorem Walk.splitAt {n : Nat} {T : Fin n → Fin n → TVal R} {u v : Fin n} :
    ∀ (p : Walk T u v) (i : Fin (p.len + 1)),
      ∃ (p1 : Walk T u (p.getVert i)) (p2 : Walk T (p.getVert i) v),
        p1.len = i.val ∧
        p1.len + p2.len = p.len ∧
        add p1.weight p2.weight = p.weight ∧
        (∀ x, p1.hasVert x → p.hasVert x) ∧
        (∀ x, p2.hasVert x → p.hasVert x) ∧
        (∀ (k : Nat) (hk2 : k ≤ p2.len) (hkp : i.val + k ≤ p.len),
          p2.getVert ⟨k, Nat.lt_succ_of_le hk2⟩ = p.getVert ⟨i.val + k, Nat.lt_succ_of_le hkp⟩)
  | .nil x, ⟨i, hi⟩ => by
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    exact ⟨.nil x, .nil x, hi0.symm, rfl, zero_add zero,
      fun _ h => h, fun _ h => h, fun _ _ _ => rfl⟩
  | .cons (u := u) r he rest, ⟨0, _⟩ =>
    ⟨.nil u, .cons r he rest, rfl, Nat.zero_add _, zero_add _,
      fun _ hx => Or.inl hx, fun _ h => h,
      fun k _ _ => Walk.getVert_irrel (.cons r he rest) (Nat.zero_add k).symm⟩
  | .cons (u := u) r he rest, ⟨i + 1, hi⟩ => by
    rcases rest.splitAt ⟨i, Nat.lt_of_succ_lt_succ hi⟩ with
      ⟨p1, p2, hlen1, hlenSum, hwt, hv1, hv2, hget⟩
    refine ⟨.cons r he p1, p2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show p1.len + 1 = i + 1; rw [hlen1]
    · show (p1.len + 1) + p2.len = rest.len + 1
      rw [Nat.add_right_comm, hlenSum]
    · show add (add r p1.weight) p2.weight = add r rest.weight
      rw [add_assoc, hwt]
    · intro x hx
      cases hx with
      | inl hx => exact Or.inl hx
      | inr hr => exact Or.inr (hv1 x hr)
    · intro x hx
      exact Or.inr (hv2 x hx)
    · intro k hk2 hkp
      have hik : i + k ≤ rest.len := Nat.le_of_succ_le_succ (by
        rw [← Nat.succ_add]; exact hkp)
      have hidx : (i + 1) + k = (i + k) + 1 := Nat.succ_add i k
      have h1 := Walk.getVert_irrel (Walk.cons r he rest)
        (i := ⟨(i + 1) + k, Nat.lt_succ_of_le hkp⟩)
        (j := ⟨(i + k) + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hik)⟩) hidx
      rw [h1]
      exact hget k hk2 hik

theorem Walk.split_on_hasVert {n : Nat} {T : Fin n → Fin n → TVal R} {u v x : Fin n}
    (p : Walk T u v) (hx : p.hasVert x) :
    ∃ (p1 : Walk T u x) (p2 : Walk T x v),
      p1.len + p2.len = p.len ∧ add p1.weight p2.weight = p.weight := by
  induction p with
  | nil y =>
    have hxy : x = y := hx
    cases hxy
    exact ⟨.nil x, .nil x, rfl, zero_add zero⟩
  | @cons u' mid w' r he rest ih =>
    cases hx with
    | inl hxu =>
      cases hxu
      exact ⟨.nil x, .cons r he rest, Nat.zero_add _, zero_add _⟩
    | inr hrest =>
      rcases ih hrest with ⟨p1, p2, hlen, hwt⟩
      refine ⟨.cons r he p1, p2, ?_, ?_⟩
      · show (p1.len + 1) + p2.len = rest.len + 1
        rw [Nat.add_right_comm, hlen]
      · show add (add r p1.weight) p2.weight = add r rest.weight
        rw [add_assoc, hwt]

theorem Walk.snoc_elim {n : Nat} {T : Fin n → Fin n → TVal R} {u v : Fin n}
    (p : Walk T u v) (hpos : 0 < p.len) :
    ∃ (mid : Fin n) (q : Walk T u mid) (r : R),
      T mid v = some r ∧ q.len + 1 = p.len ∧ add q.weight r = p.weight := by
  induction p with
  | nil _ => exact False.elim (Nat.not_lt_zero 0 hpos)
  | @cons u' mid' w' r' he' rest ih =>
    cases rest with
    | nil _ =>
      refine ⟨u', .nil u', r', he', rfl, ?_⟩
      show add zero r' = add r' zero
      rw [zero_add, add_zero]
    | @cons _ mid2 _ r2 he2 rest2 =>
      rcases ih (Nat.succ_pos rest2.len) with ⟨mid, q, r, hT, hlen, hwt⟩
      refine ⟨mid, .cons r' he' q, r, hT, ?_, ?_⟩
      · show (q.len + 1) + 1 = (rest2.len + 1) + 1
        exact congrArg Nat.succ hlen
      · show add (add r' q.weight) r = add r' (add r2 rest2.weight)
        rw [add_assoc, hwt]; rfl

-- Link between tIter and Walks
theorem tIter_le_walk {n : Nat} (T : Fin n → Fin n → TVal R) (κ : Fin n → TVal R)
    {u v : Fin n} (p : Walk T u v) :
    tLe (tIter T κ p.len v) (tAdd (κ u) (some p.weight)) := by
  induction p generalizing κ with
  | nil v =>
    show tLe (κ v) (tAdd (κ v) (some zero))
    rw [tAdd_zero_right]
    exact tLe_refl _
  | @cons u mid v r he rest ih =>
    have hstep : tLe (tIter T κ 1 mid) (tAdd (κ u) (some r)) := by
      show tLe (finMin (fun x => tAdd (κ x) (T x mid))) (tAdd (κ u) (some r))
      have h1 := finMin_le (fun x => tAdd (κ x) (T x mid)) u
      rw [he] at h1
      exact h1
    have hrest := ih (tIter T κ 1)
    have hlen_eq : rest.len + 1 = 1 + rest.len := Nat.add_comm rest.len 1
    rw [Walk.len, hlen_eq, ← tIter_add]
    have hcomb : tLe (tAdd (tIter T κ 1 mid) (some rest.weight))
                     (tAdd (κ u) (some (add r rest.weight))) := by
      cases hku : κ u with
      | none => trivial
      | some ku =>
        rw [hku] at hstep
        cases ht1 : tIter T κ 1 mid with
        | none =>
          rw [ht1] at hstep
          exact False.elim hstep
        | some a =>
          rw [ht1] at hstep
          show le (add a rest.weight) (add ku (add r rest.weight))
          rw [← add_assoc]
          exact add_le_add_right rest.weight a (add ku r) hstep
    exact tLe_trans hrest hcomb

theorem tIter_eq_some_exists {n : Nat} (T : Fin n → Fin n → TVal R) (κ : Fin n → TVal R)
    (t : Nat) (v : Fin n) {w : R} (h : tIter T κ t v = some w) :
    ∃ (u : Fin n) (ku : R) (p : Walk T u v),
      κ u = some ku ∧ p.len = t ∧ add ku p.weight = w := by
  induction t generalizing v w with
  | zero =>
    exact ⟨v, w, .nil v, h, rfl, add_zero w⟩
  | succ t ih =>
    rcases finMin_eq_some_exists h with ⟨mid, hmid⟩
    cases h1 : tIter T κ t mid with
    | none => rw [h1] at hmid; cases hmid
    | some a =>
      cases h2 : T mid v with
      | none => rw [h1, h2] at hmid; cases hmid
      | some r =>
        rw [h1, h2] at hmid
        have har : add a r = w := Option.some.inj hmid
        rcases ih mid h1 with ⟨u, ku, p, hku, hlen, hwt⟩
        refine ⟨u, ku, p.append (.cons r h2 (.nil v)), hku, ?_, ?_⟩
        · rw [Walk.len_append, hlen]; rfl
        · rw [Walk.weight_append, Walk.weight, Walk.weight, add_zero, ← add_assoc, hwt, har]

theorem pointPrior_tIter_eq_some_exists {n : Nat} (T : Fin n → Fin n → TVal R)
    (c v : Fin n) (t : Nat) {w : R} (h : tIter T (pointPrior c) t v = some w) :
    ∃ p : Walk T c v, p.len = t ∧ p.weight = w := by
  rcases tIter_eq_some_exists T (pointPrior c) t v h with ⟨u, ku, p, hku, hlen, hwt⟩
  unfold pointPrior at hku
  by_cases huc : u = c
  · simp only [huc, ite_true] at hku
    cases huc
    have hku0 : ku = zero := (Option.some.inj hku).symm
    rw [hku0, zero_add] at hwt
    exact ⟨p, hlen, hwt⟩
  · simp only [huc, ite_false] at hku
    cases hku

-- Structural predicates
def ZeroWalkLen {n : Nat} (T : Fin n → Fin n → TVal R) (u v : Fin n) (L : Nat) : Prop :=
  ∃ p : Walk T u v, p.len = L ∧ p.weight = zero

def OnZeroCycle {n : Nat} (T : Fin n → Fin n → TVal R) (v : Fin n) : Prop :=
  ∃ L : Nat, 1 ≤ L ∧ ZeroWalkLen T v v L

def SingleCriticalSCC {n : Nat} (T : Fin n → Fin n → TVal R) : Prop :=
  ∀ c1 c2 : Fin n, OnZeroCycle T c1 → OnZeroCycle T c2 →
    (∃ L1, ZeroWalkLen T c1 c2 L1) ∧ (∃ L2, ZeroWalkLen T c2 c1 L2)

def CriticalAperiodic {n : Nat} (T : Fin n → Fin n → TVal R) : Prop :=
  ∀ c : Fin n, OnZeroCycle T c →
    ∀ d : Nat, (∀ L, 1 ≤ L → ZeroWalkLen T c c L → d ∣ L) → d = 1

-- Pigeonhole on Fin (zero omega)
private def swapLast {m : Nat} (a x : Fin (m + 1)) : Fin (m + 1) :=
  if x = a then ⟨m, Nat.lt_succ_self m⟩
  else if x = ⟨m, Nat.lt_succ_self m⟩ then a
  else x

private theorem swapLast_involutive {m : Nat} (a x : Fin (m + 1)) :
    swapLast a (swapLast a x) = x := by
  unfold swapLast
  by_cases hxa : x = a
  · simp only [hxa, ite_true]
    by_cases hma : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = a
    · simp only [hma, ite_true]
    · simp only [hma, ite_false]
  · simp only [hxa, ite_false]
    by_cases hxm : x = ⟨m, Nat.lt_succ_self m⟩
    · simp only [hxm, ite_true]
    · simp only [hxm, ite_false, hxa]

private theorem swapLast_inj {m : Nat} (a : Fin (m + 1)) {x y : Fin (m + 1)}
    (h : swapLast a x = swapLast a y) : x = y := by
  have h1 := congrArg (swapLast a) h
  rw [swapLast_involutive, swapLast_involutive] at h1
  exact h1

private theorem swapLast_lt_of_ne {m : Nat} {a x : Fin (m + 1)} (h : x ≠ a) :
    (swapLast a x).val < m := by
  have hne : swapLast a x ≠ ⟨m, Nat.lt_succ_self m⟩ := by
    intro heq
    have h2 : swapLast a x = swapLast a a := by
      rw [heq]; unfold swapLast; simp only [ite_true]
    exact h (swapLast_inj a h2)
  have hlt := (swapLast a x).isLt
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
  | inl h1 => exact h1
  | inr h2 => exact False.elim (hne (Fin.ext h2))

theorem exists_dup_fin :
    ∀ {m : Nat} (f : Fin (m + 1) → Fin m),
      ∃ i j : Fin (m + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f => by
    let last : Fin (m + 1) := f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    by_cases h : ∃ i : Fin (m + 1), f i.castSucc = last
    · rcases h with ⟨i, hi⟩
      exact ⟨i.castSucc, ⟨m + 1, Nat.lt_succ_self (m + 1)⟩, i.isLt, hi⟩
    · let g : Fin (m + 1) → Fin m := fun i =>
        have hne : f i.castSucc ≠ last := fun heq => h ⟨i, heq⟩
        ⟨(swapLast last (f i.castSucc)).val, swapLast_lt_of_ne hne⟩
      rcases exists_dup_fin g with ⟨i, j, hij, hgeq⟩
      have hval : (g i).val = (g j).val := congrArg Fin.val hgeq
      have hf : f i.castSucc = f j.castSucc := swapLast_inj last (Fin.ext hval)
      exact ⟨i.castSucc, j.castSucc, hij, hf⟩

-- Walk cycle extraction for len ≥ n
theorem walk_extract_cycle {n : Nat} {T : Fin n → Fin n → TVal R} {u v : Fin n}
    (p : Walk T u v) (hlen : n ≤ p.len) :
    ∃ (x : Fin n) (p1 : Walk T u x) (cyc : Walk T x x) (p2 : Walk T x v),
      1 ≤ cyc.len ∧ cyc.len ≤ n ∧
      p1.len + cyc.len + p2.len = p.len ∧
      add p1.weight (add cyc.weight p2.weight) = p.weight ∧
      (∀ y, p1.hasVert y → p.hasVert y) ∧
      (∀ y, cyc.hasVert y → p.hasVert y) ∧
      (∀ y, p2.hasVert y → p.hasVert y) := by
  let f : Fin (n + 1) → Fin n := fun i =>
    p.getVert ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hlen)⟩
  rcases exists_dup_fin f with ⟨i, j, hij, hfij⟩
  let idxI : Fin (p.len + 1) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hlen)⟩
  rcases p.splitAt idxI with ⟨p1, prest, hlen1, hlenSum1, hwt1, hv1, hvRest, hget1⟩
  have hle_ij : i.val ≤ j.val := Nat.le_of_lt hij
  have hj_le_n : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hj_le_p : j.val ≤ p.len := Nat.le_trans hj_le_n hlen
  have hdiff_le : j.val - i.val ≤ prest.len := by
    have h1 : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hle_ij
    have h2 : i.val + (j.val - i.val) ≤ i.val + prest.len := by
      rw [h1, ← hlen1, hlenSum1]; exact hj_le_p
    exact Nat.le_of_add_le_add_left h2
  let idxD : Fin (prest.len + 1) := ⟨j.val - i.val, Nat.lt_succ_of_le hdiff_le⟩
  rcases prest.splitAt idxD with ⟨cycRaw, p2Raw, hlenCyc, hlenSum2, hwt2, hvCyc, hv2, _⟩
  have hVertEq : prest.getVert idxD = p.getVert idxI := by
    have hsum_le : i.val + (j.val - i.val) ≤ p.len := by
      rw [Nat.add_sub_of_le hle_ij]; exact hj_le_p
    have h1 := hget1 (j.val - i.val) hdiff_le hsum_le
    have h2 : p.getVert ⟨i.val + (j.val - i.val), Nat.lt_succ_of_le hsum_le⟩ = f j :=
      Walk.getVert_irrel p (Nat.add_sub_of_le hle_ij)
    rw [h1, h2, ← hfij]
  generalize hy : prest.getVert idxD = y at cycRaw p2Raw hlenCyc hlenSum2 hwt2 hvCyc hv2 hVertEq
  cases hVertEq
  refine ⟨p.getVert idxI, p1, cycRaw, p2Raw, ?_, ?_, ?_, ?_, hv1, ?_, ?_⟩
  · rw [hlenCyc]
    exact Nat.sub_pos_of_lt hij
  · rw [hlenCyc]
    exact Nat.le_trans (Nat.sub_le j.val i.val) hj_le_n
  · rw [Nat.add_assoc, hlenSum2, hlenSum1]
  · rw [hwt2, hwt1]
  · intro z hz; exact hvRest z (hvCyc z hz)
  · intro z hz; exact hvRest z (hv2 z hz)

-- Shortest-path distance dist T u v
def dist {n : Nat} (T : Fin n → Fin n → TVal R) (u v : Fin n) : TVal R :=
  finMin (fun L : Fin (n + 1) => tIter T (pointPrior u) L.val v)

theorem dist_self {n : Nat} (T : Fin n → Fin n → TVal R) (u : Fin n) :
    dist T u u = some zero := by
  apply tLe_antisymm
  · have h0 := finMin_le (fun L : Fin (n + 1) => tIter T (pointPrior u) L.val u) ⟨0, Nat.zero_lt_succ n⟩
    simp [tIter, pointPrior] at h0
    exact h0
  · apply le_finMin
    intro L
    exact zero_tLe _

theorem dist_isRanking {n : Nat} (T : Fin n → Fin n → TVal R) (u : Fin n) :
    IsRanking (dist T u) :=
  ⟨u, dist_self T u⟩

theorem dist_eq_some_exists {n : Nat} (T : Fin n → Fin n → TVal R) (u v : Fin n) {w : R}
    (h : dist T u v = some w) : ∃ p : Walk T u v, p.len ≤ n ∧ p.weight = w := by
  rcases finMin_eq_some_exists h with ⟨L, hL⟩
  rcases pointPrior_tIter_eq_some_exists T u v L.val hL with ⟨p, hlen, hwt⟩
  exact ⟨p, by rw [hlen]; exact Nat.le_of_lt_succ L.isLt, hwt⟩

theorem dist_le_walk {n : Nat} (T : Fin n → Fin n → TVal R) {u v : Fin n} (p : Walk T u v) :
    tLe (dist T u v) (some p.weight) := by
  have hmain : ∀ (k : Nat) (p : Walk T u v), p.len = k → tLe (dist T u v) (some p.weight) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro p hpk
      by_cases hle : p.len ≤ n
      · have h1 := finMin_le (fun L : Fin (n + 1) => tIter T (pointPrior u) L.val v)
          ⟨p.len, Nat.lt_succ_of_le hle⟩
        have h2 := tIter_le_walk T (pointPrior u) p
        simp [pointPrior, tAdd_zero_left] at h2
        exact tLe_trans h1 h2
      · have hn_le : n ≤ p.len := Nat.le_of_lt (Nat.lt_of_not_le hle)
        rcases walk_extract_cycle p hn_le with ⟨x, p1, cyc, p2, hcyc_pos, _, hlenSum, hwtSum, _, _, _⟩
        let p' : Walk T u v := p1.append p2
        have hlt : p'.len < k := by
          rw [← hpk, ← hlenSum, Walk.len_append]
          have h1 : p1.len + p2.len < p1.len + p2.len + cyc.len :=
            Nat.lt_add_of_pos_right hcyc_pos
          rw [Nat.add_right_comm p1.len cyc.len p2.len]
          exact h1
        have hwt_le : le p'.weight p.weight := by
          rw [← hwtSum, Walk.weight_append]
          exact add_le_add_left p1.weight p2.weight (add cyc.weight p2.weight)
            (le_add_left cyc.weight p2.weight)
        exact tLe_trans (ih p'.len hlt p' rfl) hwt_le
  exact hmain p.len p rfl

theorem dist_tri {n : Nat} (T : Fin n → Fin n → TVal R) (u v w : Fin n) :
    tLe (dist T u w) (tAdd (dist T u v) (dist T v w)) := by
  cases h1 : dist T u v with
  | none => trivial
  | some d1 =>
    cases h2 : dist T v w with
    | none => trivial
    | some d2 =>
      rcases dist_eq_some_exists T u v h1 with ⟨p, _, hp⟩
      rcases dist_eq_some_exists T v w h2 with ⟨q, _, hq⟩
      have h3 := dist_le_walk T (p.append q)
      rw [Walk.weight_append, hp, hq] at h3
      exact h3

theorem dist_is_fixed_point {n : Nat} (T : Fin n → Fin n → TVal R)
    {c : Fin n} (hc : OnZeroCycle T c) :
    tVecMul T (dist T c) = dist T c := by
  funext v
  apply tLe_antisymm
  · cases hv : dist T c v with
    | none => trivial
    | some w =>
      rcases dist_eq_some_exists T c v hv with ⟨p, _, hpw⟩
      cases hlen : p.len with
      | zero =>
        cases p with
        | nil _ =>
          have hw0 : w = zero := hpw.symm
          rw [hw0]
          rcases hc with ⟨L, hLpos, cyc, hclen, hcwt⟩
          have hpos : 0 < cyc.len := by rw [hclen]; exact hLpos
          rcases cyc.snoc_elim hpos with ⟨mid, q, r, hT, _, hqwt⟩
          rw [hcwt] at hqwt
          have ⟨hq0, hr0⟩ := add_eq_zero_iff.mp hqwt
          have h1 := finMin_le (fun u => tAdd (dist T c u) (T u c)) mid
          have h2 : tLe (tAdd (dist T c mid) (T mid c)) (some zero) := by
            rw [hT, hr0]
            have hqle := dist_le_walk T q
            rw [hq0] at hqle
            have h3 : tLe (tAdd (dist T c mid) (some zero)) (tAdd (some zero) (some zero)) :=
              tAdd_le_tAdd hqle (tLe_refl (some zero))
            exact tLe_trans h3 (by rw [tAdd_zero_right]; exact tLe_refl (some zero))
          exact tLe_trans h1 h2
        | cons _ _ _ => cases hlen
      | succ k =>
        have hpos : 0 < p.len := by rw [hlen]; exact Nat.succ_pos k
        rcases p.snoc_elim hpos with ⟨mid, q, r, hT, _, hqwt⟩
        have h1 := finMin_le (fun u => tAdd (dist T c u) (T u v)) mid
        have h2 : tLe (tAdd (dist T c mid) (T mid v)) (some w) := by
          rw [hT]
          have h3 := tAdd_le_tAdd (dist_le_walk T q) (tLe_refl (some r))
          show tLe (tAdd (dist T c mid) (some r)) (some w)
          rw [← hpw, ← hqwt]
          exact h3
        exact tLe_trans h1 h2
  · apply le_finMin
    intro u
    cases hu : dist T c u with
    | none => trivial
    | some d1 =>
      cases hT : T u v with
      | none => trivial
      | some r =>
        rcases dist_eq_some_exists T c u hu with ⟨p, _, hpw⟩
        have h3 := dist_le_walk T (p.append (.cons r hT (.nil v)))
        rw [Walk.weight_append, Walk.weight, Walk.weight, add_zero, hpw] at h3
        exact h3

-- ============================================================================
-- Part 3: Necessity Direction (holds over ANY NonnegOrderedMonoid R!)
-- ============================================================================

def NoUnreachableFiniteCycle {n : Nat} (T : Fin n → Fin n → TVal R) : Prop :=
  ∀ c u : Fin n, OnZeroCycle T c → dist T c u = none →
    ¬ ∃ cyc : Walk T u u, 1 ≤ cyc.len

theorem eq_limit_of_fixed_point {n : Nat} (T : Fin n → Fin n → TVal R)
    {κstar κ : Fin n → TVal R}
    (hConv : ∀ κ', IsRanking κ' → ∃ t0, ∀ t, t0 ≤ t → tIter T κ' t = κstar)
    (hRank : IsRanking κ) (hFix : tVecMul T κ = κ) : κ = κstar := by
  have hIter : ∀ t, tIter T κ t = κ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => show tVecMul T (tIter T κ t) = κ; rw [ih, hFix]
  rcases hConv κ hRank with ⟨t0, ht0⟩
  have h1 := ht0 t0 (Nat.le_refl t0)
  rw [hIter t0] at h1
  exact h1

theorem dist_eq_limit_of_onZeroCycle {n : Nat} (T : Fin n → Fin n → TVal R)
    {κstar : Fin n → TVal R}
    (hConv : ∀ κ', IsRanking κ' → ∃ t0, ∀ t, t0 ≤ t → tIter T κ' t = κstar)
    {c : Fin n} (hc : OnZeroCycle T c) : dist T c = κstar :=
  eq_limit_of_fixed_point T hConv (dist_isRanking T c) (dist_is_fixed_point T hc)

theorem single_scc_of_global_conv {n : Nat} (T : Fin n → Fin n → TVal R)
    (hG : GlobalFiniteConv T) : SingleCriticalSCC T := by
  rcases hG with ⟨κstar, _, hConv⟩
  intro c1 c2 hc1 hc2
  have h1 : dist T c1 = κstar := dist_eq_limit_of_onZeroCycle T hConv hc1
  have h2 : dist T c2 = κstar := dist_eq_limit_of_onZeroCycle T hConv hc2
  have hd12 : dist T c1 c2 = some zero := by rw [h1, ← h2]; exact dist_self T c2
  have hd21 : dist T c2 c1 = some zero := by rw [h2, ← h1]; exact dist_self T c1
  rcases dist_eq_some_exists T c1 c2 hd12 with ⟨p12, _, hw12⟩
  rcases dist_eq_some_exists T c2 c1 hd21 with ⟨p21, _, hw21⟩
  exact ⟨⟨p12.len, p12, rfl, hw12⟩, ⟨p21.len, p21, rfl, hw21⟩⟩

private theorem my_dvd_sub {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a - b := by
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  exact ⟨x - y, (Nat.mul_sub_left_distrib d x y).symm⟩

theorem critical_aperiodic_of_global_conv {n : Nat} (T : Fin n → Fin n → TVal R)
    (hG : GlobalFiniteConv T) : CriticalAperiodic T := by
  rcases hG with ⟨κstar, _, hConv⟩
  intro c hc d hd
  have hdist : dist T c = κstar := dist_eq_limit_of_onZeroCycle T hConv hc
  have hlimc : κstar c = some zero := by rw [← hdist]; exact dist_self T c
  rcases hConv (pointPrior c) (pointPrior_isRanking c) with ⟨t0, ht0⟩
  have h1 : tIter T (pointPrior c) (t0 + 1) c = some zero := by
    rw [ht0 (t0 + 1) (Nat.le_succ t0), hlimc]
  have h2 : tIter T (pointPrior c) (t0 + 2) c = some zero := by
    rw [ht0 (t0 + 2) (Nat.le_trans (Nat.le_succ t0) (Nat.le_succ (t0 + 1))), hlimc]
  rcases pointPrior_tIter_eq_some_exists T c c (t0 + 1) h1 with ⟨p1, hl1, hw1⟩
  rcases pointPrior_tIter_eq_some_exists T c c (t0 + 2) h2 with ⟨p2, hl2, hw2⟩
  have hd1 : d ∣ t0 + 1 := hd (t0 + 1) (Nat.succ_pos t0) ⟨p1, hl1, hw1⟩
  have hd2 : d ∣ t0 + 2 := hd (t0 + 2) (Nat.succ_pos (t0 + 1)) ⟨p2, hl2, hw2⟩
  have hsub : (t0 + 2) - (t0 + 1) = 1 := by
    rw [Nat.succ_sub_succ, Nat.add_sub_cancel_left]
  have hd_one : d ∣ 1 := by rw [← hsub]; exact my_dvd_sub hd2 hd1
  exact Nat.eq_one_of_dvd_one hd_one

theorem unreachable_finite_cycle_blocks_convergence_arch {n : Nat} (T : Fin n → Fin n → TVal R)
    (hG : GlobalFiniteConv T) : NoUnreachableFiniteCycle T := by
  rcases hG with ⟨κstar, _, hConv⟩
  intro c u hc hUnreach ⟨cyc, hpos⟩
  have hdist : dist T c = κstar := dist_eq_limit_of_onZeroCycle T hConv hc
  have hlimu : κstar u = none := by rw [← hdist]; exact hUnreach
  rcases hConv (pointPrior u) (pointPrior_isRanking u) with ⟨t0, ht0⟩
  let p : Walk T u u := cyc.repeat (t0 + 1)
  have ht1_ge : t0 ≤ p.len := by
    have hlen : p.len = (t0 + 1) * cyc.len := Walk.len_repeat cyc (t0 + 1)
    rw [hlen]
    have h2 : t0 + 1 ≤ (t0 + 1) * cyc.len := by
      calc t0 + 1 = (t0 + 1) * 1 := (Nat.mul_one (t0 + 1)).symm
        _ ≤ (t0 + 1) * cyc.len := Nat.mul_le_mul_left (t0 + 1) hpos
    exact Nat.le_trans (Nat.le_succ t0) h2
  have hle := tIter_le_walk T (pointPrior u) p
  rw [ht0 p.len ht1_ge, hlimu] at hle
  simp [pointPrior, tAdd, tLe] at hle

theorem global_finite_conv_necessary {n : Nat} (T : Fin n → Fin n → TVal R)
    (hG : GlobalFiniteConv T) :
    SingleCriticalSCC T ∧ CriticalAperiodic T ∧ NoUnreachableFiniteCycle T :=
  ⟨single_scc_of_global_conv T hG,
   critical_aperiodic_of_global_conv T hG,
   unreachable_finite_cycle_blocks_convergence_arch T hG⟩

-- Pointwise ↔ Uniform convergence equivalence (over any NonnegOrderedMonoid R!)
private theorem exists_max_nat_fin {n : Nat} (f : Fin n → Nat) :
    ∃ M : Nat, ∀ i : Fin n, f i ≤ M := by
  have aux : ∀ (m : Nat) (hm : m ≤ n), ∃ M : Nat, ∀ i : Fin n, i.val < m → f i ≤ M := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨M, hM⟩
      refine ⟨M + f ⟨m, hm⟩, fun i hi => ?_⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact Nat.le_trans (hM i hlt) (Nat.le_add_right M _)
      | inr heq =>
        have hfi : i = ⟨m, hm⟩ := Fin.ext heq
        rw [hfi]
        exact Nat.le_add_left _ M
  rcases aux n (Nat.le_refl n) with ⟨M, hM⟩
  exact ⟨M, fun i => hM i i.isLt⟩

theorem global_finite_conv_iff_uniform {n : Nat} (T : Fin n → Fin n → TVal R) :
    GlobalFiniteConv T ↔ GlobalFiniteConvUniform T := by
  constructor
  · rintro ⟨κstar, hRank, hConv⟩
    have hpt : ∀ i : Fin n, ∃ ti : Nat, ∀ t, ti ≤ t → tIter T (pointPrior i) t = κstar :=
      fun i => hConv (pointPrior i) (pointPrior_isRanking i)
    let f : Fin n → Nat := fun i => Classical.choose (hpt i)
    have hf : ∀ i : Fin n, ∀ t, f i ≤ t → tIter T (pointPrior i) t = κstar :=
      fun i => Classical.choose_spec (hpt i)
    rcases exists_max_nat_fin f with ⟨t0, ht0⟩
    refine ⟨κstar, hRank, t0, fun κ hκ t ht => ?_⟩
    rcases hκ with ⟨i0, hi0⟩
    funext v
    apply tLe_antisymm
    · have hle_pt : ∀ u, tLe (κ u) (pointPrior i0 u) := by
        intro u
        unfold pointPrior
        by_cases h : u = i0
        · simp only [h, ite_true, hi0]; exact le_refl zero
        · simp only [h, ite_false]; trivial
      have h1 : tLe (tIter T κ t v) (tIter T (pointPrior i0) t v) := by
        clear ht hi0
        induction t generalizing v with
        | zero => exact hle_pt v
        | succ t ih =>
          apply le_finMin
          intro u
          exact tLe_trans (finMin_le (fun x => tAdd (tIter T κ t x) (T x v)) u)
            (tAdd_le_tAdd (ih u) (tLe_refl (T u v)))
      rw [hf i0 t (Nat.le_trans (ht0 i0) ht)] at h1
      exact h1
    · cases hval : tIter T κ t v with
      | none => trivial
      | some w =>
        rcases tIter_eq_some_exists T κ t v hval with ⟨u, ku, p, _, hplen, hwt⟩
        have hwalk := tIter_le_walk T (pointPrior u) p
        rw [hplen, hf u t (Nat.le_trans (ht0 u) ht)] at hwalk
        simp [pointPrior, tAdd_zero_left] at hwalk
        exact tLe_trans hwalk (by rw [← hwt]; exact le_add_left ku p.weight)
  · rintro ⟨κstar, hRank, t0, hU⟩
    exact ⟨κstar, hRank, fun κ hκ => ⟨t0, hU κ hκ⟩⟩

-- ============================================================================
-- Part 4: Sufficiency Direction & Full Iff (`global_finite_conv_iff_arch`)
-- ============================================================================

-- Kernel zero-walk helpers
private def iterNext {n : Nat} (next : Fin n → Fin n) : Nat → Fin n → Fin n
  | 0, u     => u
  | k + 1, u => iterNext next k (next u)

private def zeroWalkIter {n : Nat} {T : Fin n → Fin n → TVal R}
    (next : Fin n → Fin n) (hnext : ∀ u, T u (next u) = some zero) :
    (k : Nat) → (u : Fin n) → Walk T u (iterNext next k u)
  | 0, u     => .nil u
  | k + 1, u => .cons zero (hnext u) (zeroWalkIter next hnext k (next u))

private theorem zeroWalkIter_len {n : Nat} {T : Fin n → Fin n → TVal R}
    (next : Fin n → Fin n) (hnext : ∀ u, T u (next u) = some zero)
    (k : Nat) (u : Fin n) : (zeroWalkIter next hnext k u).len = k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => show (zeroWalkIter next hnext k (next u)).len + 1 = k + 1; rw [ih]

private theorem zeroWalkIter_weight {n : Nat} {T : Fin n → Fin n → TVal R}
    (next : Fin n → Fin n) (hnext : ∀ u, T u (next u) = some zero)
    (k : Nat) (u : Fin n) : (zeroWalkIter next hnext k u).weight = zero := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => show add zero (zeroWalkIter next hnext k (next u)).weight = zero; rw [ih, zero_add]

private theorem iterNext_add {n : Nat} (next : Fin n → Fin n) (a b : Nat) (u : Fin n) :
    iterNext next (a + b) u = iterNext next b (iterNext next a u) := by
  induction a generalizing u with
  | zero => simp [iterNext]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (next u)

theorem exists_zeroWalk_to_onZeroCycle {n : Nat} {T : Fin n → Fin n → TVal R}
    (hK : IsSpohnKernel T) (u : Fin n) :
    ∃ (c : Fin n) (p : Walk T u c), p.weight = zero ∧ OnZeroCycle T c := by
  let next : Fin n → Fin n := fun x => Classical.choose (hK x)
  have hnext : ∀ x, T x (next x) = some zero := fun x => Classical.choose_spec (hK x)
  let seq : Fin (n + 1) → Fin n := fun i => iterNext next i.val u
  rcases exists_dup_fin seq with ⟨i, j, hij, hseq⟩
  let c : Fin n := iterNext next i.val u
  have hcyc_end : iterNext next (j.val - i.val) c = c := by
    have h1 := iterNext_add next i.val (j.val - i.val) u
    rw [Nat.add_sub_of_le (Nat.le_of_lt hij)] at h1
    rw [← h1]
    exact hseq.symm
  let pTo : Walk T u c := zeroWalkIter next hnext i.val u
  let cycRaw : Walk T c (iterNext next (j.val - i.val) c) :=
    zeroWalkIter next hnext (j.val - i.val) c
  have hlenRaw : cycRaw.len = j.val - i.val := zeroWalkIter_len next hnext (j.val - i.val) c
  have hwtRaw : cycRaw.weight = zero := zeroWalkIter_weight next hnext (j.val - i.val) c
  have hcast : ∀ {w : Fin n} (p : Walk T c w), p.len = j.val - i.val → p.weight = zero → w = c → ZeroWalkLen T c c (j.val - i.val) := by
    intro w p hl hw heq; subst heq; exact ⟨p, hl, hw⟩
  have hc : OnZeroCycle T c := ⟨j.val - i.val, Nat.sub_pos_of_lt hij, hcast cycRaw hlenRaw hwtRaw hcyc_end⟩
  exact ⟨c, pTo, zeroWalkIter_weight next hnext i.val u, hc⟩

theorem exists_onZeroCycle_of_kernel {n : Nat} (hn : 0 < n) {T : Fin n → Fin n → TVal R}
    (hK : IsSpohnKernel T) : ∃ c : Fin n, OnZeroCycle T c := by
  rcases exists_zeroWalk_to_onZeroCycle hK ⟨0, hn⟩ with ⟨c, _, _, hc⟩
  exact ⟨c, hc⟩

theorem exists_short_zeroWalk_to_c0 {n : Nat} {T : Fin n → Fin n → TVal R}
    (hK : IsSpohnKernel T) (hSCC : SingleCriticalSCC T)
    {c0 : Fin n} (hc0 : OnZeroCycle T c0) (u : Fin n) :
    ∃ p : Walk T u c0, p.len ≤ n ∧ p.weight = zero := by
  rcases exists_zeroWalk_to_onZeroCycle hK u with ⟨c, p1, hw1, hc⟩
  rcases (hSCC c c0 hc hc0).1 with ⟨_, p2, _, hw2⟩
  have hd : dist T u c0 = some zero := by
    apply tLe_antisymm
    · have h := dist_le_walk T (p1.append p2)
      rw [Walk.weight_append, hw1, hw2, zero_add] at h
      exact h
    · exact zero_tLe _
  exact dist_eq_some_exists T u c0 hd

-- Pure-Nat Bézout & Schur/Frobenius semigroup lemma (zero Int, zero List, zero omega!)
private theorem bezout_nat :
    ∀ x y : Nat, ∃ a b : Nat,
      a * x + Nat.gcd x y = b * y ∨ b * y + Nat.gcd x y = a * x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y
    cases x with
    | zero =>
      refine ⟨0, 1, Or.inl ?_⟩
      simp [Nat.gcd_zero_left]
    | succ x' =>
      have hpos : 0 < x' + 1 := Nat.succ_pos x'
      have hlt : y % (x' + 1) < x' + 1 := Nat.mod_lt y hpos
      rcases ih (y % (x' + 1)) hlt (x' + 1) with ⟨a, b, hab⟩
      have hgcd : Nat.gcd (x' + 1) y = Nat.gcd (y % (x' + 1)) (x' + 1) := Nat.gcd_rec (x' + 1) y
      have hdiv : (x' + 1) * (y / (x' + 1)) + y % (x' + 1) = y := Nat.div_add_mod y (x' + 1)
      have hay : a * (y / (x' + 1)) * (x' + 1) + a * (y % (x' + 1)) = a * y := by
        calc a * (y / (x' + 1)) * (x' + 1) + a * (y % (x' + 1))
            = a * ((y / (x' + 1)) * (x' + 1)) + a * (y % (x' + 1)) := by rw [Nat.mul_assoc]
          _ = a * ((x' + 1) * (y / (x' + 1))) + a * (y % (x' + 1)) := by rw [Nat.mul_comm (y / (x' + 1))]
          _ = a * ((x' + 1) * (y / (x' + 1)) + y % (x' + 1)) := (Nat.mul_add a _ _).symm
          _ = a * y := by rw [hdiv]
      rw [hgcd]
      cases hab with
      | inl h1 =>
        refine ⟨a * (y / (x' + 1)) + b, a, Or.inr ?_⟩
        calc a * y + Nat.gcd (y % (x' + 1)) (x' + 1)
            = (a * (y / (x' + 1)) * (x' + 1) + a * (y % (x' + 1))) + Nat.gcd (y % (x' + 1)) (x' + 1) := by rw [← hay]
          _ = a * (y / (x' + 1)) * (x' + 1) + (a * (y % (x' + 1)) + Nat.gcd (y % (x' + 1)) (x' + 1)) := by rw [Nat.add_assoc]
          _ = a * (y / (x' + 1)) * (x' + 1) + b * (x' + 1) := by rw [h1]
          _ = (a * (y / (x' + 1)) + b) * (x' + 1) := (Nat.add_mul _ _ _).symm
      | inr h2 =>
        refine ⟨a * (y / (x' + 1)) + b, a, Or.inl ?_⟩
        calc (a * (y / (x' + 1)) + b) * (x' + 1) + Nat.gcd (y % (x' + 1)) (x' + 1)
            = a * (y / (x' + 1)) * (x' + 1) + (b * (x' + 1) + Nat.gcd (y % (x' + 1)) (x' + 1)) := by
                rw [Nat.add_mul, Nat.add_assoc]
          _ = a * (y / (x' + 1)) * (x' + 1) + a * (y % (x' + 1)) := by rw [h2]
          _ = a * y := hay

private theorem bezout_nat_pos {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧
      (a * x + Nat.gcd x y = b * y ∨ b * y + Nat.gcd x y = a * x) := by
  rcases bezout_nat x y with ⟨a, b, hab⟩
  refine ⟨a + y, b + x, Nat.le_trans hy (Nat.le_add_left y a),
          Nat.le_trans hx (Nat.le_add_left x b), ?_⟩
  cases hab with
  | inl h1 =>
    left
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm y x, Nat.add_right_comm, h1]
  | inr h2 =>
    right
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm x y, Nat.add_right_comm, h2]

private theorem semigroup_mul_closed {S : Nat → Prop} (hAdd : ∀ a b, S a → S b → S (a + b))
    {k a : Nat} (hk : 1 ≤ k) (ha : S a) : S (k * a) := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero 0 hk)
  | succ k =>
    induction k with
    | zero => rw [Nat.one_mul]; exact ha
    | succ k ih =>
      rw [Nat.succ_mul]
      exact hAdd _ _ (ih (Nat.succ_pos k)) ha

theorem semigroup_eventually_all_of_coprime (S : Nat → Prop)
    (hAdd : ∀ a b, S a → S b → S (a + b))
    (hNe : ∃ a, 1 ≤ a ∧ S a)
    (hCoprime : ∀ d, (∀ L, 1 ≤ L → S L → d ∣ L) → d = 1) :
    ∃ K : Nat, ∀ t, K ≤ t → S t := by
  have hDiff : ∀ g : Nat, 1 ≤ g → (∃ p q, S p ∧ S q ∧ p = q + g) →
      ∃ p q, S p ∧ S q ∧ p = q + 1 := by
    intro g
    induction g using Nat.strongRecOn with
    | ind g ih =>
      intro hg ⟨p, q, hp, hq, hpq⟩
      by_cases hg1 : g = 1
      · rw [hg1] at hpq; exact ⟨p, q, hp, hq, hpq⟩
      · have hnotall : ¬ (∀ L, 1 ≤ L → S L → g ∣ L) := fun hall => hg1 (hCoprime g hall)
        have hex : ∃ y, 1 ≤ y ∧ S y ∧ ¬ (g ∣ y) := by
          apply Classical.byContradiction
          intro hno
          apply hnotall
          intro L hL hSL
          apply Classical.byContradiction
          intro hnd
          exact hno ⟨L, hL, hSL, hnd⟩
        rcases hex with ⟨y, hy1, hSy, hnd⟩
        let g' := Nat.gcd g y
        have hg'_pos : 1 ≤ g' := Nat.gcd_pos_of_pos_left y hg
        have hg'_dvd_g : g' ∣ g := Nat.gcd_dvd_left g y
        have hg'_dvd_y : g' ∣ y := Nat.gcd_dvd_right g y
        have hg'_le : g' ≤ g := Nat.le_of_dvd hg hg'_dvd_g
        have hg'_lt : g' < g := by
          cases Nat.lt_or_eq_of_le hg'_le with
          | inl hlt => exact hlt
          | inr heq =>
            have hgy : g ∣ y := by rw [← heq]; exact hg'_dvd_y
            exact False.elim (hnd hgy)
        rcases bezout_nat_pos hg hy1 with ⟨a, b, ha1, hb1, hab⟩
        have hSap : S (a * p) := semigroup_mul_closed hAdd ha1 hp
        have hSaq : S (a * q) := semigroup_mul_closed hAdd ha1 hq
        have hSby : S (b * y) := semigroup_mul_closed hAdd hb1 hSy
        have hap_eq : a * p = a * q + a * g := by rw [hpq, Nat.mul_add]
        cases hab with
        | inl h1 =>
          have heq : a * q + b * y = a * p + g' := by
            rw [← h1, ← Nat.add_assoc, ← hap_eq]
          exact ih g' hg'_lt hg'_pos ⟨a * q + b * y, a * p, hAdd _ _ hSaq hSby, hSap, heq⟩
        | inr h2 =>
          have heq : a * p = (a * q + b * y) + g' := by
            rw [Nat.add_assoc, h2, ← hap_eq]
          exact ih g' hg'_lt hg'_pos ⟨a * p, a * q + b * y, hSap, hAdd _ _ hSaq hSby, heq⟩
  rcases hNe with ⟨a, ha1, hSa⟩
  rcases hDiff a ha1 ⟨a + a, a, hAdd a a hSa hSa, hSa, rfl⟩ with ⟨p, q, hSp, hSq, hpq⟩
  by_cases hq0 : q = 0
  · rw [hq0, Nat.zero_add] at hpq
    refine ⟨1, fun t ht => ?_⟩
    have h1 := semigroup_mul_closed hAdd ht hSp
    rw [hpq, Nat.mul_one] at h1
    exact h1
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    refine ⟨q * q, fun t ht => ?_⟩
    let d := t / q
    let r := t % q
    have hr_lt : r < q := Nat.mod_lt t hqpos
    have hq_le_d : q ≤ d := (Nat.le_div_iff_mul_le hqpos).mpr ht
    have hr_lt_d : r < d := Nat.lt_of_lt_of_le hr_lt hq_le_d
    have hsub_pos : 1 ≤ d - r := Nat.sub_pos_of_lt hr_lt_d
    have ht_eq : t = (d - r) * q + r * p := by
      have hdiv : q * d + r = t := Nat.div_add_mod t q
      have hsub_add : d - r + r = d := Nat.sub_add_cancel (Nat.le_of_lt hr_lt_d)
      rw [hpq, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul, hsub_add,
          Nat.mul_comm d q, hdiv]
    rw [ht_eq]
    by_cases hr0 : r = 0
    · rw [hr0, Nat.zero_mul, Nat.add_zero]
      exact semigroup_mul_closed hAdd (by rw [← hr0]; exact hsub_pos) hSq
    · exact hAdd _ _ (semigroup_mul_closed hAdd hsub_pos hSq)
                     (semigroup_mul_closed hAdd (Nat.pos_of_ne_zero hr0) hSp)

-- Eliminating external ε-gap hypothesis via minNonzeroEdge?
def optMinNonzero (acc : Option R) (x : TVal R) : Option R :=
  match x with
  | none => acc
  | some r =>
    if r = zero then acc
    else match acc with
      | none => some r
      | some a => some (minR a r)

private theorem optMinNonzero_none_elim {acc : Option R} {x : TVal R}
    (h : optMinNonzero acc x = none) :
    acc = none ∧ (∀ r, x = some r → r = zero) := by
  cases x with
  | none => exact ⟨h, fun _ h1 => by cases h1⟩
  | some r =>
    dsimp only [optMinNonzero] at h
    by_cases hr : r = zero
    · simp only [hr, ite_true] at h
      exact ⟨h, fun r' h1 => by rw [← Option.some.inj h1]; exact hr⟩
    · simp only [hr, ite_false] at h
      cases acc with
      | none => cases h
      | some a => cases h

private theorem optMinNonzero_some_elim {acc : Option R} {x : TVal R} {ε : R}
    (h : optMinNonzero acc x = some ε) :
    (∀ a, acc = some a → le ε a) ∧
    (∀ r, x = some r → r ≠ zero → le ε r) ∧
    ((∃ a, acc = some a ∧ ε = a) ∨ (∃ r, x = some r ∧ r ≠ zero ∧ ε = r)) := by
  cases x with
  | none =>
    dsimp only [optMinNonzero] at h
    exact ⟨fun a ha => by rw [ha] at h; rw [Option.some.inj h]; exact le_refl ε,
           fun _ hx => (by cases hx),
           Or.inl ⟨ε, h, rfl⟩⟩
  | some r =>
    dsimp only [optMinNonzero] at h
    by_cases hr : r = zero
    · simp only [hr, ite_true] at h
      exact ⟨fun a ha => by rw [ha] at h; rw [Option.some.inj h]; exact le_refl ε,
             fun r' hx hne => False.elim (hne (by rw [← Option.some.inj hx]; exact hr)),
             Or.inl ⟨ε, h, rfl⟩⟩
    · simp only [hr, ite_false] at h
      cases acc with
      | none =>
        have hε : r = ε := Option.some.inj h
        exact ⟨fun _ ha => (by cases ha),
               fun r' hx _ => by rw [← Option.some.inj hx, hε]; exact le_refl ε,
               Or.inr ⟨r, rfl, hr, hε.symm⟩⟩
      | some a =>
        have hε : minR a r = ε := Option.some.inj h
        have hcase : ε = a ∨ ε = r := by
          rw [← hε]; unfold minR; split
          · exact Or.inl rfl
          · exact Or.inr rfl
        refine ⟨fun a' ha => by rw [← Option.some.inj ha, ← hε]; exact minR_le_left a r,
                fun r' hx _ => by rw [← Option.some.inj hx, ← hε]; exact minR_le_right a r,
                ?_⟩
        cases hcase with
        | inl h1 => exact Or.inl ⟨a, rfl, h1⟩
        | inr h2 => exact Or.inr ⟨r, rfl, hr, h2⟩

private def minNonzeroRowAux {n : Nat} (row : Fin n → TVal R) : (m : Nat) → m ≤ n → Option R
  | 0, _      => none
  | m + 1, hm => optMinNonzero (minNonzeroRowAux row m (Nat.le_of_succ_le hm)) (row ⟨m, hm⟩)

private def minNonzeroMatAux {n : Nat} (T : Fin n → Fin n → TVal R) : (m : Nat) → m ≤ n → Option R
  | 0, _      => none
  | m + 1, hm =>
    optMinNonzero (minNonzeroMatAux T m (Nat.le_of_succ_le hm))
      (minNonzeroRowAux (T ⟨m, hm⟩) n (Nat.le_refl n))

private theorem minNonzeroRowAux_spec {n : Nat} (row : Fin n → TVal R) :
    ∀ (m : Nat) (hm : m ≤ n),
      (minNonzeroRowAux row m hm = none → ∀ j : Fin n, j.val < m → ∀ r, row j = some r → r = zero) ∧
      (∀ ε, minNonzeroRowAux row m hm = some ε →
        ε ≠ zero ∧ ∀ j : Fin n, j.val < m → ∀ r, row j = some r → r ≠ zero → le ε r)
  | 0, _ => ⟨fun _ _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ h => by cases h⟩
  | m + 1, hm => by
    rcases minNonzeroRowAux_spec row m (Nat.le_of_succ_le hm) with ⟨ihN, ihS⟩
    constructor
    · intro h j hj r hrj
      rcases optMinNonzero_none_elim h with ⟨hPrev, hCur⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hlt => exact ihN hPrev j hlt r hrj
      | inr heq =>
        have hfj : j = ⟨m, hm⟩ := Fin.ext heq
        rw [hfj] at hrj
        exact hCur r hrj
    · intro ε h
      rcases optMinNonzero_some_elim h with ⟨hLePrev, hLeCur, hSrc⟩
      have hε_ne : ε ≠ zero := by
        cases hSrc with
        | inl h1 =>
          rcases h1 with ⟨a, ha, hεa⟩
          rw [hεa]
          exact (ihS a ha).1
        | inr h2 =>
          rcases h2 with ⟨r, _, hrne, hεr⟩
          rw [hεr]
          exact hrne
      refine ⟨hε_ne, fun j hj r hrj hrne => ?_⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hlt =>
        cases hprev : minNonzeroRowAux row m (Nat.le_of_succ_le hm) with
        | none => exact False.elim (hrne (ihN hprev j hlt r hrj))
        | some a => exact le_trans ε a r (hLePrev a hprev) ((ihS a hprev).2 j hlt r hrj hrne)
      | inr heq =>
        have hfj : j = ⟨m, hm⟩ := Fin.ext heq
        rw [hfj] at hrj
        exact hLeCur r hrj hrne

theorem min_nonzero_edge_or_all_zero {n : Nat} (T : Fin n → Fin n → TVal R) :
    (∃ ε : R, ε ≠ zero ∧ ∀ i j r, T i j = some r → r ≠ zero → le ε r) ∨
    (∀ i j r, T i j = some r → r = zero) := by
  have hmat : ∀ (m : Nat) (hm : m ≤ n),
      (minNonzeroMatAux T m hm = none →
        ∀ i : Fin n, i.val < m → ∀ j r, T i j = some r → r = zero) ∧
      (∀ ε, minNonzeroMatAux T m hm = some ε →
        ε ≠ zero ∧ ∀ i : Fin n, i.val < m → ∀ j r, T i j = some r → r ≠ zero → le ε r) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ h => by cases h⟩
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨ihN, ihS⟩
      rcases minNonzeroRowAux_spec (T ⟨m, hm⟩) n (Nat.le_refl n) with ⟨rowN, rowS⟩
      constructor
      · intro h i hi j r hij
        rcases optMinNonzero_none_elim h with ⟨hPrev, hCur⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt => exact ihN hPrev i hlt j r hij
        | inr heq =>
          have hfi : i = ⟨m, hm⟩ := Fin.ext heq
          rw [hfi] at hij
          cases hrow : minNonzeroRowAux (T ⟨m, hm⟩) n (Nat.le_refl n) with
          | none => exact rowN hrow j j.isLt r hij
          | some a => exact False.elim ((rowS a hrow).1 (hCur a hrow))
      · intro ε h
        rcases optMinNonzero_some_elim h with ⟨hLePrev, hLeCur, hSrc⟩
        have hε_ne : ε ≠ zero := by
          cases hSrc with
          | inl h1 => rcases h1 with ⟨a, ha, hεa⟩; rw [hεa]; exact (ihS a ha).1
          | inr h2 => rcases h2 with ⟨r, _, hrne, hεr⟩; rw [hεr]; exact hrne
        refine ⟨hε_ne, fun i hi j r hij hrne => ?_⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt =>
          cases hprev : minNonzeroMatAux T m (Nat.le_of_succ_le hm) with
          | none => exact False.elim (hrne (ihN hprev i hlt j r hij))
          | some a => exact le_trans ε a r (hLePrev a hprev) ((ihS a hprev).2 i hlt j r hij hrne)
        | inr heq =>
          have hfi : i = ⟨m, hm⟩ := Fin.ext heq
          rw [hfi] at hij
          cases hrow : minNonzeroRowAux (T ⟨m, hm⟩) n (Nat.le_refl n) with
          | none => exact False.elim (hrne (rowN hrow j j.isLt r hij))
          | some a =>
            have ha_ne := (rowS a hrow).1
            exact le_trans ε a r (hLeCur a hrow ha_ne) ((rowS a hrow).2 j j.isLt r hij hrne)
  rcases hmat n (Nat.le_refl n) with ⟨hN, hS⟩
  cases h : minNonzeroMatAux T n (Nat.le_refl n) with
  | none => exact Or.inr (fun i j r hij => hN h i i.isLt j r hij)
  | some ε =>
    rcases hS ε h with ⟨hεne, hεle⟩
    exact Or.inl ⟨ε, hεne, fun i j r hij hrne => hεle i i.isLt j r hij hrne⟩

theorem walk_weight_ge_nonzero_edge {n : Nat} {T : Fin n → Fin n → TVal R} {u v : Fin n}
    (p : Walk T u v) (hne : p.weight ≠ zero) :
    ∃ i j r, T i j = some r ∧ r ≠ zero ∧ le r p.weight := by
  induction p with
  | nil _ => exact False.elim (hne rfl)
  | @cons u' mid' w' r he rest ih =>
    by_cases hr : r = zero
    · have hrest_ne : rest.weight ≠ zero := by
        intro h0
        apply hne
        show add r rest.weight = zero
        rw [hr, h0, zero_add]
      rcases ih hrest_ne with ⟨i, j, r', hT, hr'ne, hr'le⟩
      exact ⟨i, j, r', hT, hr'ne, le_trans r' rest.weight (add r rest.weight) hr'le (le_add_left r rest.weight)⟩
    · exact ⟨u', mid', r, he, hr, le_add_right r rest.weight⟩

theorem walk_weight_ge_of_avoids_critical_arch {n : Nat} {T : Fin n → Fin n → TVal R}
    {ε : R} (hε : ∀ i j r, T i j = some r → r ≠ zero → le ε r) :
    ∀ (k : Nat) {u v : Fin n} (p : Walk T u v),
      k * n ≤ p.len →
      (∀ x, p.hasVert x → ¬ OnZeroCycle T x) →
      le (nsmulR k ε) p.weight
  | 0, _, _, _, _, _ => zero_le _
  | k + 1, u, v, p, hlen, havoid => by
    have hn_le : n ≤ p.len := by
      have h1 : n ≤ (k + 1) * n := by
        rw [Nat.succ_mul]
        exact Nat.le_add_left n (k * n)
      exact Nat.le_trans h1 hlen
    rcases walk_extract_cycle p hn_le with
      ⟨x, p1, cyc, p2, hcyc_pos, hcyc_le, hlenSum, hwtSum, hv1, hvCyc, hv2⟩
    have hx_not_crit : ¬ OnZeroCycle T x := havoid x (hvCyc x cyc.hasVert_start)
    have hcyc_ne : cyc.weight ≠ zero := fun h0 => hx_not_crit ⟨cyc.len, hcyc_pos, cyc, rfl, h0⟩
    rcases walk_weight_ge_nonzero_edge cyc hcyc_ne with ⟨i, j, r, hT, hrne, hrle⟩
    have hε_le_cyc : le ε cyc.weight := le_trans ε r cyc.weight (hε i j r hT hrne) hrle
    let p' : Walk T u v := p1.append p2
    have hlen' : k * n ≤ p'.len := by
      have h1 : k * n + n ≤ p'.len + n := by
        rw [← Nat.succ_mul, Walk.len_append]
        have h2 : p.len ≤ (p1.len + p2.len) + n := by
          rw [← hlenSum, Nat.add_right_comm p1.len cyc.len p2.len]
          exact Nat.add_le_add_left hcyc_le (p1.len + p2.len)
        exact Nat.le_trans hlen h2
      exact Nat.le_of_add_le_add_right h1
    have havoid' : ∀ y, p'.hasVert y → ¬ OnZeroCycle T y := by
      intro y hy
      cases (Walk.hasVert_append p1 p2 y).mp hy with
      | inl h1 => exact havoid y (hv1 y h1)
      | inr h2 => exact havoid y (hv2 y h2)
    have ih := walk_weight_ge_of_avoids_critical_arch hε k p' hlen' havoid'
    show le (add ε (nsmulR k ε)) p.weight
    rw [← hwtSum, ← add_assoc, add_comm p1.weight cyc.weight, add_assoc]
    have hwt' : p'.weight = add p1.weight p2.weight := Walk.weight_append p1 p2
    rw [← hwt']
    exact add_le_add hε_le_cyc ih

-- Maximum finite distance from c0
private def maxFinDistAux {n : Nat} (T : Fin n → Fin n → TVal R) (c0 : Fin n) :
    (m : Nat) → m ≤ n → R
  | 0, _      => zero
  | m + 1, hm =>
    let prev := maxFinDistAux T c0 m (Nat.le_of_succ_le hm)
    match dist T c0 ⟨m, hm⟩ with
    | none   => prev
    | some d => maxR prev d

private theorem le_maxFinDistAux {n : Nat} (T : Fin n → Fin n → TVal R) (c0 : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n) (v : Fin n), v.val < m → ∀ d, dist T c0 v = some d →
      le d (maxFinDistAux T c0 m hm)
  | 0, _, _, hv, _, _ => False.elim (Nat.not_lt_zero _ hv)
  | m + 1, hm, v, hv, d, hdv => by
    show le d (match dist T c0 ⟨m, hm⟩ with
      | none => maxFinDistAux T c0 m (Nat.le_of_succ_le hm)
      | some dm => maxR (maxFinDistAux T c0 m (Nat.le_of_succ_le hm)) dm)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with
    | inl hlt =>
      have hih := le_maxFinDistAux T c0 m (Nat.le_of_succ_le hm) v hlt d hdv
      cases dist T c0 ⟨m, hm⟩ with
      | none => exact hih
      | some dm => exact le_trans d _ _ hih (maxR_ge_left _ dm)
    | inr heq =>
      have hfv : v = ⟨m, hm⟩ := Fin.ext heq
      rw [hfv] at hdv
      rw [hdv]
      exact maxR_ge_right _ d

theorem global_finite_conv_sufficient_arch {R : Type} [NonnegArch R]
    {n : Nat} (hn : 0 < n) (T : Fin n → Fin n → TVal R)
    (hK : IsSpohnKernel T)
    (hSCC : SingleCriticalSCC T)
    (hAper : CriticalAperiodic T)
    (hNoUnreach : NoUnreachableFiniteCycle T) :
    GlobalFiniteConv T := by
  rcases exists_onZeroCycle_of_kernel hn hK with ⟨c0, hc0⟩
  have hS_add : ∀ a b, ZeroWalkLen T c0 c0 a → ZeroWalkLen T c0 c0 b →
      ZeroWalkLen T c0 c0 (a + b) := by
    rintro a b ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
    exact ⟨p.append q, Walk.len_append p q, by rw [Walk.weight_append, hp, hq, zero_add]⟩
  rcases hc0 with ⟨L0, hL0pos, hL0z⟩
  have hS_ne : ∃ a, 1 ≤ a ∧ ZeroWalkLen T c0 c0 a := ⟨L0, hL0pos, hL0z⟩
  have hc0' : OnZeroCycle T c0 := ⟨L0, hL0pos, hL0z⟩
  rcases semigroup_eventually_all_of_coprime (ZeroWalkLen T c0 c0) hS_add hS_ne (hAper c0 hc0')
    with ⟨K, hK_frob⟩
  let M : R := maxFinDistAux T c0 n (Nat.le_refl n)
  have hM_bound : ∀ v d, dist T c0 v = some d → NonnegOrderedMonoid.le d M :=
    fun v d hdv => le_maxFinDistAux T c0 n (Nat.le_refl n) v v.isLt d hdv
  have hkM_exists : ∃ kM : Nat,
      ∀ {u v : Fin n} (p : Walk T u v),
        kM * n ≤ p.len →
        (∀ x, p.hasVert x → ¬ OnZeroCycle T x) →
        NonnegOrderedMonoid.le M p.weight := by
    cases min_nonzero_edge_or_all_zero T with
    | inl hε_ex =>
      rcases hε_ex with ⟨ε, hεne, hεle⟩
      rcases NonnegArch.arch ε M hεne with ⟨kM, hkM⟩
      refine ⟨kM, fun p hlen havoid => ?_⟩
      exact NonnegOrderedMonoid.le_trans M (nsmulR kM ε) p.weight hkM
        (walk_weight_ge_of_avoids_critical_arch hεle kM p hlen havoid)
    | inr hall0 =>
      refine ⟨1, fun p hlen havoid => ?_⟩
      rw [Nat.one_mul] at hlen
      rcases walk_extract_cycle p hlen with ⟨x, _, cyc, _, hcyc_pos, _, _, _, _, hvCyc, _⟩
      have hcyc_w0 : cyc.weight = NonnegOrderedMonoid.zero := by
        apply Classical.byContradiction
        intro hne
        rcases walk_weight_ge_nonzero_edge cyc hne with ⟨i, j, r, hT, hrne, _⟩
        exact hrne (hall0 i j r hT)
      exact False.elim (havoid x (hvCyc x cyc.hasVert_start) ⟨cyc.len, hcyc_pos, cyc, rfl, hcyc_w0⟩)
  rcases hkM_exists with ⟨kM, hkM⟩
  let t0 : Nat := (n + n + K) + (kM + 1) * n
  refine ⟨dist T c0, dist_isRanking T c0, fun κ hκ => ⟨t0, fun t ht => ?_⟩⟩
  rcases hκ with ⟨w0, hw0⟩
  funext v
  apply tLe_antisymm
  · cases hdv : dist T c0 v with
    | none => trivial
    | some d =>
      rcases exists_short_zeroWalk_to_c0 hK hSCC hc0' w0 with ⟨p1, hp1len, hp1w⟩
      rcases dist_eq_some_exists T c0 v hdv with ⟨p3, hp3len, hp3w⟩
      have hsum_le : p1.len + p3.len + K ≤ t := by
        have h1 : p1.len + p3.len ≤ n + n := Nat.add_le_add hp1len hp3len
        have h2 : p1.len + p3.len + K ≤ n + n + K := Nat.add_le_add_right h1 K
        exact Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right _ _) ht)
      let midLen : Nat := t - (p1.len + p3.len)
      have hK_le_mid : K ≤ midLen := by
        have h1 : p1.len + p3.len + K ≤ p1.len + p3.len + midLen := by
          rw [Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ K) hsum_le)]
          exact hsum_le
        exact Nat.le_of_add_le_add_left h1
      rcases hK_frob midLen hK_le_mid with ⟨p2, hp2len, hp2w⟩
      let p : Walk T w0 v := p1.append (p2.append p3)
      have hplen : p.len = t := by
        rw [Walk.len_append, Walk.len_append, hp2len]
        have h1 : p1.len + (midLen + p3.len) = (p1.len + p3.len) + midLen := by
          rw [Nat.add_comm midLen p3.len, ← Nat.add_assoc]
        rw [h1]
        exact Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ K) hsum_le)
      have hpwt : p.weight = d := by
        rw [Walk.weight_append, Walk.weight_append, hp1w, hp2w, hp3w,
            NonnegOrderedMonoid.zero_add, NonnegOrderedMonoid.zero_add]
      have hle := tIter_le_walk T κ p
      rw [hplen, hw0, hpwt, tAdd_zero_left] at hle
      exact hle
  · cases hval : tIter T κ t v with
    | none => trivial
    | some w =>
      rcases tIter_eq_some_exists T κ t v hval with ⟨u, ku, p, _, hplen, hwt⟩
      by_cases hvis : ∃ x, p.hasVert x ∧ OnZeroCycle T x
      · rcases hvis with ⟨x, hxvert, hxcrit⟩
        rcases p.split_on_hasVert hxvert with ⟨p1, p2, _, hwtSplit⟩
        rcases (hSCC c0 x hc0' hxcrit).1 with ⟨_, q0x, _, hq0xw⟩
        have hdist_x : dist T c0 x = some NonnegOrderedMonoid.zero := by
          apply tLe_antisymm
          · have h := dist_le_walk T q0x; rw [hq0xw] at h; exact h
          · exact zero_tLe _
        have htri := dist_tri T c0 x v
        rw [hdist_x, tAdd_zero_left] at htri
        have hle1 : tLe (dist T c0 v) (some p2.weight) :=
          tLe_trans htri (dist_le_walk T p2)
        have hle2 : NonnegOrderedMonoid.le p2.weight w := by
          rw [← hwt, ← hwtSplit]
          exact NonnegOrderedMonoid.le_trans p2.weight (NonnegOrderedMonoid.add p1.weight p2.weight) _
            (le_add_left p1.weight p2.weight) (le_add_left ku _)
        exact tLe_trans hle1 hle2
      · have havoid : ∀ x, p.hasVert x → ¬ OnZeroCycle T x :=
          fun x hx hcrit => hvis ⟨x, hx, hcrit⟩
        cases hdv : dist T c0 v with
        | none =>
          have hn_le : n ≤ p.len := by
            rw [hplen]
            have h1 : n ≤ (kM + 1) * n := by
              rw [Nat.succ_mul]; exact Nat.le_add_left n (kM * n)
            exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_left _ _) ht)
          rcases walk_extract_cycle p hn_le with ⟨x, _, cyc, p2, hcyc_pos, _, _, _, _, _, _⟩
          cases hdx : dist T c0 x with
          | none => exact False.elim (hNoUnreach c0 x hc0' hdx ⟨cyc, hcyc_pos⟩)
          | some dx =>
            have htri := dist_tri T c0 x v
            rw [hdv, hdx] at htri
            have hle := tLe_trans htri (tAdd_le_tAdd (tLe_refl (some dx)) (dist_le_walk T p2))
            exact False.elim hle
        | some d =>
          have hkM_le : kM * n ≤ p.len := by
            rw [hplen]
            have h1 : kM * n ≤ (kM + 1) * n := by
              rw [Nat.succ_mul]; exact Nat.le_add_right (kM * n) n
            exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_left _ _) ht)
          have hM_le_p : NonnegOrderedMonoid.le M p.weight := hkM p hkM_le havoid
          have hd_le_M : NonnegOrderedMonoid.le d M := hM_bound v d hdv
          show NonnegOrderedMonoid.le d w
          rw [← hwt]
          exact NonnegOrderedMonoid.le_trans d M _ hd_le_M
            (NonnegOrderedMonoid.le_trans M p.weight _ hM_le_p (le_add_left ku p.weight))

/-- Main Theorem: Complete Archimedean Necessary & Sufficient Characterization -/
theorem global_finite_conv_iff_arch {R : Type} [NonnegArch R]
    {n : Nat} (hn : 0 < n) (T : Fin n → Fin n → TVal R) (hK : IsSpohnKernel T) :
    GlobalFiniteConv T ↔
      SingleCriticalSCC T ∧ CriticalAperiodic T ∧ NoUnreachableFiniteCycle T :=
  ⟨global_finite_conv_necessary T,
   fun ⟨h1, h2, h3⟩ => global_finite_conv_sufficient_arch hn T hK h1 h2 h3⟩

end OrderedMonoidTheory

-- ============================================================================
-- Part 5: Concrete Instances (Nat, QNonneg) & Non-Archimedean Counterexample
-- ============================================================================

-- 5.1 Nat instance
instance instNonnegOrderedMonoidNat : NonnegOrderedMonoid Nat where
  zero := 0
  add := Nat.add
  le := Nat.le
  decLe := fun a b => Nat.decLe a b
  decEq := inferInstance
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  le_refl := Nat.le_refl
  le_trans := fun _ _ _ => Nat.le_trans
  le_antisymm := fun _ _ => Nat.le_antisymm
  le_total := Nat.le_total
  zero_le := Nat.zero_le
  add_le_add_left := fun c _ _ h => Nat.add_le_add_left h c

private theorem nsmulR_nat_eq_mul (k a : Nat) : nsmulR k a = k * a := by
  induction k with
  | zero => change 0 = 0 * a; exact (Nat.zero_mul a).symm
  | succ k ih =>
    show a + nsmulR k a = (k + 1) * a
    rw [ih, Nat.succ_mul, Nat.add_comm]

instance instNonnegArchNat : NonnegArch Nat where
  arch := fun ε M hε => by
    refine ⟨M, ?_⟩
    show M ≤ nsmulR M ε
    rw [nsmulR_nat_eq_mul]
    have h1 : 1 ≤ ε := Nat.pos_of_ne_zero hε
    calc M = M * 1 := (Nat.mul_one M).symm
      _ ≤ M * ε := Nat.mul_le_mul_left M h1

theorem global_finite_conv_iff_nat {n : Nat} (hn : 0 < n)
    (T : Fin n → Fin n → TVal Nat) (hK : IsSpohnKernel T) :
    GlobalFiniteConv T ↔
      SingleCriticalSCC T ∧ CriticalAperiodic T ∧ NoUnreachableFiniteCycle T :=
  global_finite_conv_iff_arch hn T hK

-- 5.2 QNonneg (ℚ≥0) instance from scratch (zero Mathlib)
structure QRaw where
  num : Nat
  den : Nat
  den_pos : 0 < den

def QEquiv (a b : QRaw) : Prop := a.num * b.den = b.num * a.den

private theorem qEquiv_refl (a : QRaw) : QEquiv a a := rfl
private theorem qEquiv_symm {a b : QRaw} (h : QEquiv a b) : QEquiv b a := h.symm
private theorem qEquiv_trans {a b c : QRaw} (hab : QEquiv a b) (hbc : QEquiv b c) : QEquiv a c := by
  unfold QEquiv at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den   := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.den_pos h1

instance instSetoidQRaw : Setoid QRaw where
  r := QEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

abbrev QNonneg := Quotient instSetoidQRaw

namespace QNonneg

def zero : QNonneg := Quotient.mk' ⟨0, 1, Nat.zero_lt_one⟩

def addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private theorem mul4_swap (x y z w : Nat) : (x * y) * (z * w) = (x * z) * (y * w) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm y z w, ← Nat.mul_assoc]

private theorem addRaw_resp {a1 a2 b1 b2 : QRaw} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    QEquiv (addRaw a1 b1) (addRaw a2 b2) := by
  unfold QEquiv addRaw at *
  simp only []
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc (a1.num * b1.den) * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := mul4_swap _ _ _ _
      _ = (a2.num * a1.den) * (b2.den * b1.den) := by rw [ha, Nat.mul_comm b1.den b2.den]
      _ = (a2.num * b2.den) * (a1.den * b1.den) := mul4_swap _ _ _ _
  have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc (b1.num * a1.den) * (a2.den * b2.den)
        = (b1.num * a1.den) * (b2.den * a2.den) := by rw [Nat.mul_comm a2.den b2.den]
      _ = (b1.num * b2.den) * (a1.den * a2.den) := mul4_swap _ _ _ _
      _ = (b2.num * b1.den) * (a2.den * a1.den) := by rw [hb, Nat.mul_comm a1.den a2.den]
      _ = (b2.num * a2.den) * (b1.den * a1.den) := mul4_swap _ _ _ _
      _ = (b2.num * a2.den) * (a1.den * b1.den) := by rw [Nat.mul_comm b1.den a1.den]
  rw [h1, h2]

def add : QNonneg → QNonneg → QNonneg :=
  Quotient.lift₂ (fun a b => Quotient.mk' (addRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addRaw_resp ha hb))

def leRaw (a b : QRaw) : Prop := a.num * b.den ≤ b.num * a.den

private theorem leRaw_resp {a1 a2 b1 b2 : QRaw} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    leRaw a1 b1 = leRaw a2 b2 := by
  apply propext
  unfold leRaw QEquiv at *
  have hL : (a2.num * b2.den) * (a1.den * b1.den) = (a1.num * b1.den) * (a2.den * b2.den) := by
    calc (a2.num * b2.den) * (a1.den * b1.den)
        = (a2.num * a1.den) * (b2.den * b1.den) := mul4_swap _ _ _ _
      _ = (a1.num * a2.den) * (b1.den * b2.den) := by rw [← ha, Nat.mul_comm b2.den b1.den]
      _ = (a1.num * b1.den) * (a2.den * b2.den) := mul4_swap _ _ _ _
  have hR : (b2.num * a2.den) * (a1.den * b1.den) = (b1.num * a1.den) * (a2.den * b2.den) := by
    calc (b2.num * a2.den) * (a1.den * b1.den)
        = (b2.num * a2.den) * (b1.den * a1.den) := by rw [Nat.mul_comm a1.den b1.den]
      _ = (b2.num * b1.den) * (a2.den * a1.den) := mul4_swap _ _ _ _
      _ = (b1.num * b2.den) * (a1.den * a2.den) := by rw [← hb, Nat.mul_comm a2.den a1.den]
      _ = (b1.num * a1.den) * (b2.den * a2.den) := mul4_swap _ _ _ _
      _ = (b1.num * a1.den) * (a2.den * b2.den) := by rw [Nat.mul_comm b2.den a2.den]
  constructor
  · intro h
    have hmul : (a2.num * b2.den) * (a1.den * b1.den) ≤ (b2.num * a2.den) * (a1.den * b1.den) := by
      rw [hL, hR]
      exact Nat.mul_le_mul_right (a2.den * b2.den) h
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos a1.den_pos b1.den_pos)
  · intro h
    have hmul : (a1.num * b1.den) * (a2.den * b2.den) ≤ (b1.num * a1.den) * (a2.den * b2.den) := by
      rw [← hL, ← hR]
      exact Nat.mul_le_mul_right (a1.den * b1.den) h
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos a2.den_pos b2.den_pos)

def le : QNonneg → QNonneg → Prop :=
  Quotient.lift₂ leRaw (fun _ _ _ _ ha hb => leRaw_resp ha hb)

private theorem q_zero_add (x : QNonneg) : add zero x = x := by
  induction x using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    show (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
    simp [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul]

private theorem q_add_zero (x : QNonneg) : add x zero = x := by
  induction x using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    show (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
    simp [Nat.zero_mul, Nat.add_zero, Nat.mul_one]

private theorem q_add_comm (x y : QNonneg) : add x y = add y x := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
           (b.num * a.den + a.num * b.den) * (a.den * b.den)
      rw [Nat.add_comm (a.num * b.den), Nat.mul_comm b.den a.den]

private theorem q_add_assoc (x y z : QNonneg) : add (add x y) z = add x (add y z) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        apply Quotient.sound
        show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
             (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den)
        rw [Nat.mul_assoc a.den b.den c.den]
        apply congrArg (· * (a.den * (b.den * c.den)))
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
            Nat.add_assoc, Nat.mul_comm a.den c.den, Nat.mul_comm a.den b.den,
            ← Nat.mul_assoc c.num b.den a.den]

private theorem q_le_refl (x : QNonneg) : le x x := by
  induction x using Quotient.ind with
  | _ a => exact Nat.le_refl _

private theorem q_le_trans (x y z : QNonneg) (h1 : le x y) (h2 : le y z) : le x z := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        show a.num * c.den ≤ c.num * a.den
        have hmul : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
          calc (a.num * c.den) * b.den
              = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
            _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
            _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
            _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
            _ = (c.num * a.den) * b.den := by rw [Nat.mul_right_comm]
        exact Nat.le_of_mul_le_mul_right hmul b.den_pos

private theorem q_le_antisymm (x y : QNonneg) (h1 : le x y) (h2 : le y x) : x = y := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b => exact Quotient.sound (Nat.le_antisymm h1 h2)

private theorem q_le_total (x y : QNonneg) : le x y ∨ le y x := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b => exact Nat.le_total (a.num * b.den) (b.num * a.den)

private theorem q_zero_le (x : QNonneg) : le zero x := by
  induction x using Quotient.ind with
  | _ a => show 0 * a.den ≤ a.num * 1; rw [Nat.zero_mul]; exact Nat.zero_le _

private theorem q_add_le_add_left (c x y : QNonneg) (h : le x y) : le (add c x) (add c y) := by
  induction c using Quotient.ind with
  | _ c =>
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        show (c.num * a.den + a.num * c.den) * (c.den * b.den) ≤
             (c.num * b.den + b.num * c.den) * (c.den * a.den)
        rw [Nat.add_mul, Nat.add_mul]
        have h1 : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm a.den c.den b.den,
              Nat.mul_left_comm b.den c.den a.den, Nat.mul_comm a.den b.den]
        have h2 : a.num * c.den * (c.den * b.den) ≤ b.num * c.den * (c.den * a.den) := by
          have hl : a.num * c.den * (c.den * b.den) = (a.num * b.den) * (c.den * c.den) := by
            calc a.num * c.den * (c.den * b.den)
                = a.num * (c.den * (c.den * b.den)) := Nat.mul_assoc _ _ _
              _ = a.num * ((c.den * c.den) * b.den) := by rw [← Nat.mul_assoc c.den c.den b.den]
              _ = a.num * (b.den * (c.den * c.den)) := by rw [Nat.mul_comm (c.den * c.den) b.den]
              _ = (a.num * b.den) * (c.den * c.den) := (Nat.mul_assoc _ _ _).symm
          have hr : b.num * c.den * (c.den * a.den) = (b.num * a.den) * (c.den * c.den) := by
            calc b.num * c.den * (c.den * a.den)
                = b.num * (c.den * (c.den * a.den)) := Nat.mul_assoc _ _ _
              _ = b.num * ((c.den * c.den) * a.den) := by rw [← Nat.mul_assoc c.den c.den a.den]
              _ = b.num * (a.den * (c.den * c.den)) := by rw [Nat.mul_comm (c.den * c.den) a.den]
              _ = (b.num * a.den) * (c.den * c.den) := (Nat.mul_assoc _ _ _).symm
          rw [hl, hr]; exact Nat.mul_le_mul_right (c.den * c.den) h
        rw [h1]; exact Nat.add_le_add_left h2 _

noncomputable instance instNonnegOrderedMonoidQNonneg : NonnegOrderedMonoid QNonneg where
  zero := zero
  add := add
  le := le
  decLe := fun x y => Classical.propDecidable (le x y)
  decEq := fun x y => Classical.propDecidable (x = y)
  zero_add := q_zero_add
  add_zero := q_add_zero
  add_assoc := q_add_assoc
  add_comm := q_add_comm
  le_refl := q_le_refl
  le_trans := q_le_trans
  le_antisymm := q_le_antisymm
  le_total := q_le_total
  zero_le := q_zero_le
  add_le_add_left := q_add_le_add_left

private theorem nsmul_qraw (k : Nat) (a : QRaw) :
    nsmulR k (Quotient.mk' a : QNonneg) = Quotient.mk' ⟨k * a.num, a.den, a.den_pos⟩ := by
  induction k with
  | zero =>
    apply Quotient.sound
    show 0 * a.den = 0 * a.num * 1
    simp [Nat.zero_mul]
  | succ k ih =>
    show add (Quotient.mk' a) (nsmulR k (Quotient.mk' a)) = _
    rw [ih]
    apply Quotient.sound
    show (a.num * a.den + k * a.num * a.den) * a.den = (k + 1) * a.num * (a.den * a.den)
    rw [Nat.succ_mul, Nat.add_comm (k * a.num) a.num, Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc a.num a.den a.den, Nat.mul_assoc (k * a.num) a.den a.den]

noncomputable instance instNonnegArchQNonneg : NonnegArch QNonneg where
  arch := fun ε M hε => by
    induction ε using Quotient.ind with
    | _ a =>
      induction M using Quotient.ind with
      | _ b =>
        have ha_pos : 1 ≤ a.num := by
          apply Nat.pos_of_ne_zero
          intro ha0
          apply hε
          apply Quotient.sound
          show a.num * 1 = 0 * a.den
          rw [ha0]; simp
        refine ⟨b.num * a.den, ?_⟩
        change le (Quotient.mk' b) (nsmulR (b.num * a.den) (Quotient.mk' a))
        rw [nsmul_qraw]
        show b.num * a.den ≤ (b.num * a.den) * a.num * b.den
        rw [Nat.mul_assoc]
        have h1 : 1 ≤ a.num * b.den := Nat.mul_pos ha_pos b.den_pos
        calc b.num * a.den = (b.num * a.den) * 1 := (Nat.mul_one _).symm
          _ ≤ (b.num * a.den) * (a.num * b.den) := Nat.mul_le_mul_left _ h1

end QNonneg

theorem global_finite_conv_iff_qnonneg {n : Nat} (hn : 0 < n)
    (T : Fin n → Fin n → TVal QNonneg) (hK : IsSpohnKernel T) :
    GlobalFiniteConv T ↔
      SingleCriticalSCC T ∧ CriticalAperiodic T ∧ NoUnreachableFiniteCycle T :=
  global_finite_conv_iff_arch hn T hK

-- 5.3 Non-Archimedean Counterexample: LexNat := Nat × Nat
abbrev LexNat := Nat × Nat

def lexAdd (a b : LexNat) : LexNat := (a.1 + b.1, a.2 + b.2)
def lexZero : LexNat := (0, 0)
def lexLe (a b : LexNat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

instance instDecLexLe : DecidableRel lexLe := fun a b => by
  unfold lexLe; infer_instance

instance instNonnegOrderedMonoidLexNat : NonnegOrderedMonoid LexNat where
  zero := lexZero
  add := lexAdd
  le := lexLe
  decLe := instDecLexLe
  decEq := inferInstance
  zero_add := fun a => Prod.ext (Nat.zero_add a.1) (Nat.zero_add a.2)
  add_zero := fun a => Prod.ext (Nat.add_zero a.1) (Nat.add_zero a.2)
  add_assoc := fun a b c => Prod.ext (Nat.add_assoc a.1 b.1 c.1) (Nat.add_assoc a.2 b.2 c.2)
  add_comm := fun a b => Prod.ext (Nat.add_comm a.1 b.1) (Nat.add_comm a.2 b.2)
  le_refl := fun a => Or.inr ⟨rfl, Nat.le_refl a.2⟩
  le_trans := fun a b c h1 h2 => by
    cases h1 with
    | inl h1lt =>
      cases h2 with
      | inl h2lt => exact Or.inl (Nat.lt_trans h1lt h2lt)
      | inr h2eq => exact Or.inl (by rw [← h2eq.1]; exact h1lt)
    | inr h1eq =>
      cases h2 with
      | inl h2lt => exact Or.inl (by rw [h1eq.1]; exact h2lt)
      | inr h2eq => exact Or.inr ⟨Eq.trans h1eq.1 h2eq.1, Nat.le_trans h1eq.2 h2eq.2⟩
  le_antisymm := fun a b h1 h2 => by
    cases h1 with
    | inl h1lt =>
      cases h2 with
      | inl h2lt => exact False.elim (Nat.lt_asymm h1lt h2lt)
      | inr h2eq => exact False.elim (Nat.lt_irrefl a.1 (by rw [h2eq.1] at h1lt; exact h1lt))
    | inr h1eq =>
      cases h2 with
      | inl h2lt => exact False.elim (Nat.lt_irrefl b.1 (by rw [h1eq.1] at h2lt; exact h2lt))
      | inr h2eq => exact Prod.ext h1eq.1 (Nat.le_antisymm h1eq.2 h2eq.2)
  le_total := fun a b => by
    cases Nat.lt_or_ge a.1 b.1 with
    | inl hlt => exact Or.inl (Or.inl hlt)
    | inr hge =>
      cases Nat.lt_or_eq_of_le hge with
      | inl hgt => exact Or.inr (Or.inl hgt)
      | inr heq =>
        cases Nat.le_total a.2 b.2 with
        | inl hle => exact Or.inl (Or.inr ⟨heq.symm, hle⟩)
        | inr hge2 => exact Or.inr (Or.inr ⟨heq, hge2⟩)
  zero_le := fun a => by
    rcases a with ⟨a1, a2⟩
    cases a1 with
    | zero => exact Or.inr ⟨rfl, Nat.zero_le a2⟩
    | succ k => exact Or.inl (Nat.succ_pos k)
  add_le_add_left := fun c a b h => by
    cases h with
    | inl hlt => exact Or.inl (Nat.add_lt_add_left hlt c.1)
    | inr heq => exact Or.inr ⟨congrArg (c.1 + ·) heq.1, Nat.add_le_add_left heq.2 c.2⟩

private theorem nsmul_lex_01 (k : Nat) : nsmulR k ((0, 1) : LexNat) = (0, k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show lexAdd (0, 1) (nsmulR k (0, 1)) = (0, k + 1)
    rw [ih]
    exact Prod.ext rfl (Nat.add_comm 1 k)

theorem lexNat_not_arch :
    ¬ (∀ ε M : LexNat, ε ≠ lexZero → ∃ k : Nat, lexLe M (nsmulR k ε)) := by
  intro h
  have hne : ((0, 1) : LexNat) ≠ lexZero := by intro heq; cases heq
  rcases h (0, 1) (1, 0) hne with ⟨k, hk⟩
  rw [nsmul_lex_01] at hk
  cases hk with
  | inl hlt => exact Nat.not_lt_zero 1 hlt
  | inr heq => exact Nat.succ_ne_zero 0 heq.1

/-- Smallest 2×2 non-Archimedean counterexample kernel:
    T_nonarch = [[(0,0), (1,0)], [(0,0), (0,1)]] -/
def T_nonarch : Fin 2 → Fin 2 → TVal LexNat
  | ⟨0, _⟩, ⟨0, _⟩ => some (0, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => some (1, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => some (0, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => some (0, 1)

theorem T_nonarch_isKernel : IsSpohnKernel T_nonarch := by
  intro u
  rcases u with ⟨val, hlt⟩
  cases val with
  | zero => exact ⟨⟨0, Nat.zero_lt_succ 1⟩, rfl⟩
  | succ val' =>
    cases val' with
    | zero => exact ⟨⟨0, Nat.zero_lt_succ 1⟩, rfl⟩
    | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))

private theorem T_nonarch_0_onZeroCycle : OnZeroCycle T_nonarch ⟨0, Nat.zero_lt_succ 1⟩ :=
  ⟨1, Nat.le_refl 1, .cons (0, 0) rfl (.nil ⟨0, Nat.zero_lt_succ 1⟩), rfl, rfl⟩

private theorem T_nonarch_1_not_onZeroCycle : ¬ OnZeroCycle T_nonarch ⟨1, Nat.lt_succ_self 1⟩ := by
  rintro ⟨L, hL, p, hplen, hpwt⟩
  have hpos : 0 < p.len := by rw [hplen]; exact hL
  rcases p.snoc_elim hpos with ⟨mid, q, r, hT, _, hqwt⟩
  rw [hpwt] at hqwt
  have hr0 : r = (0, 0) := (add_eq_zero_iff.mp hqwt).2
  rcases mid with ⟨mval, hmlt⟩
  cases mval with
  | zero =>
    have h1 : (1, 0) = r := Option.some.inj hT
    rw [hr0] at h1; cases h1
  | succ mval' =>
    cases mval' with
    | zero =>
      have h1 : (0, 1) = r := Option.some.inj hT
      rw [hr0] at h1; cases h1
    | succ _ =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hmlt)))

theorem T_nonarch_three_conds :
    SingleCriticalSCC T_nonarch ∧ CriticalAperiodic T_nonarch ∧ NoUnreachableFiniteCycle T_nonarch := by
  have hOnly0 : ∀ c : Fin 2, OnZeroCycle T_nonarch c → c = ⟨0, Nat.zero_lt_succ 1⟩ := by
    intro c hc
    rcases c with ⟨val, hlt⟩
    cases val with
    | zero => rfl
    | succ val' =>
      cases val' with
      | zero => exact False.elim (T_nonarch_1_not_onZeroCycle hc)
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))
  refine ⟨?_, ?_, ?_⟩
  · intro c1 c2 hc1 hc2
    rw [hOnly0 c1 hc1, hOnly0 c2 hc2]
    exact ⟨⟨0, .nil _, rfl, rfl⟩, ⟨0, .nil _, rfl, rfl⟩⟩
  · intro c hc d hd
    rw [hOnly0 c hc] at hd
    have h1 : d ∣ 1 := hd 1 (Nat.le_refl 1) ⟨.cons (0, 0) rfl (.nil _), rfl, rfl⟩
    exact Nat.eq_one_of_dvd_one h1
  · intro c u hc hUnreach
    rw [hOnly0 c hc] at hUnreach
    rcases u with ⟨uval, hult⟩
    cases uval with
    | zero =>
      have h0 := dist_self T_nonarch ⟨0, Nat.zero_lt_succ 1⟩
      rw [hUnreach] at h0; cases h0
    | succ uval' =>
      cases uval' with
      | zero =>
        have h1 := dist_le_walk T_nonarch (.cons (1, 0) rfl (.nil ⟨1, Nat.lt_succ_self 1⟩) :
          Walk T_nonarch ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩)
        rw [hUnreach] at h1
        exact False.elim h1
      | succ _ =>
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hult)))

private theorem T_nonarch_iter_point1 (t : Nat) :
    tIter T_nonarch (pointPrior ⟨1, Nat.lt_succ_self 1⟩) (t + 1) ⟨0, Nat.zero_lt_succ 1⟩ = some (0, 0) ∧
    tIter T_nonarch (pointPrior ⟨1, Nat.lt_succ_self 1⟩) (t + 1) ⟨1, Nat.lt_succ_self 1⟩ = some (0, t + 1) := by
  induction t with
  | zero =>
    constructor <;> rfl
  | succ t ih =>
    rcases ih with ⟨ih0, ih1⟩
    have h0 : tIter T_nonarch (pointPrior ⟨1, Nat.lt_succ_self 1⟩) (t + 2) ⟨0, Nat.zero_lt_succ 1⟩ =
        tMin (tAdd (tIter T_nonarch (pointPrior ⟨1, Nat.lt_succ_self 1⟩) (t + 1) ⟨0, Nat.zero_lt_succ 1⟩)
                   (T_nonarch ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩))
             (tAdd (tIter T_nonarch (pointPrior ⟨1, Nat.lt_succ_self 1⟩) (t + 1) ⟨1, Nat.lt_succ_self 1⟩)
                   (T_nonarch ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_succ 1⟩)) := rfl
    have h1 : tIter T_nonarch (pointPrior ⟨1, Nat.lt_succ_self 1⟩) (t + 2) ⟨1, Nat.lt_succ_self 1⟩ =
        tMin (tAdd (tIter T_nonarch (pointPrior ⟨1, Nat.lt_succ_self 1⟩) (t + 1) ⟨0, Nat.zero_lt_succ 1⟩)
                   (T_nonarch ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩))
             (tAdd (tIter T_nonarch (pointPrior ⟨1, Nat.lt_succ_self 1⟩) (t + 1) ⟨1, Nat.lt_succ_self 1⟩)
                   (T_nonarch ⟨1, Nat.lt_succ_self 1⟩ ⟨1, Nat.lt_succ_self 1⟩)) := rfl
    constructor
    · rw [h0, ih0, ih1]
      show some (if lexLe (0, 0) (0, t + 1) then (0, 0) else (0, t + 1)) = some (0, 0)
      have hle : lexLe (0, 0) (0, t + 1) := Or.inr ⟨rfl, Nat.zero_le _⟩
      simp only [hle, ite_true]
    · rw [h1, ih0, ih1]
      show some (if lexLe (1, 0) (0, t + 2) then (1, 0) else (0, t + 2)) = some (0, t + 2)
      have hnot : ¬ lexLe (1, 0) (0, t + 2) := by
        intro hl
        cases hl with
        | inl hlt => exact Nat.not_lt_zero 1 hlt
        | inr heq => exact Nat.succ_ne_zero 0 heq.1
      simp only [hnot, ite_false]

theorem T_nonarch_not_global_conv : ¬ GlobalFiniteConv T_nonarch := by
  rintro ⟨κstar, _, hConv⟩
  rcases hConv (pointPrior ⟨1, Nat.lt_succ_self 1⟩) (pointPrior_isRanking _) with ⟨t0, ht0⟩
  have h1 := congrFun (ht0 (t0 + 1) (Nat.le_succ t0)) ⟨1, Nat.lt_succ_self 1⟩
  have h2 := congrFun (ht0 (t0 + 2) (Nat.le_trans (Nat.le_succ t0) (Nat.le_succ (t0 + 1))))
               ⟨1, Nat.lt_succ_self 1⟩
  rw [(T_nonarch_iter_point1 t0).2] at h1
  rw [(T_nonarch_iter_point1 (t0 + 1)).2] at h2
  have heq : ((0, t0 + 1) : LexNat) = (0, t0 + 2) := Option.some.inj (Eq.trans h1 h2.symm)
  have hnat : t0 + 1 = t0 + 2 := congrArg Prod.snd heq
  exact Nat.ne_of_lt (Nat.lt_succ_self (t0 + 1)) hnat

end SpohnArch

-- ============================================================================
-- Part 6: Axiom Audit (#print axioms)
-- ============================================================================

#print axioms SpohnArch.global_finite_conv_necessary
#print axioms SpohnArch.global_finite_conv_sufficient_arch
#print axioms SpohnArch.global_finite_conv_iff_arch
#print axioms SpohnArch.global_finite_conv_iff_uniform
#print axioms SpohnArch.global_finite_conv_iff_nat
#print axioms SpohnArch.global_finite_conv_iff_qnonneg
#print axioms SpohnArch.lexNat_not_arch
#print axioms SpohnArch.T_nonarch_three_conds
#print axioms SpohnArch.T_nonarch_not_global_conv
