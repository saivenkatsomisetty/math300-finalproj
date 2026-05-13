import Mathlib
import Math2001.Tactic.Basic  -- provides simple_induction, numbers, extra, rel

/-!
# Bacteria Growth: bacteria n = 2^n + 1
We model a population that doubles each step but loses one individual:
  bacteria 0     = 2
  bacteria (n+1) = 2 * bacteria n - 1
Main result: bacteria n = 2^n + 1
-/
def bacteria : ℕ → ℤ
  | 0     => 2
  | n + 1 => 2 * bacteria n - 1

-- Concrete checks
example : bacteria 0 = 2  := by rw [bacteria]
example : bacteria 1 = 3  := by decide
example : bacteria 2 = 5  := by decide
example : bacteria 3 = 9  := by decide
example : bacteria 4 = 17 := by decide

/-!
## Lemma 1: bacteria n ≥ 2
-/
lemma bacteria_ge_two (n : ℕ) : bacteria n ≥ 2 := by
  simple_induction n with k IH
  · -- base case
    calc bacteria 0 = 2 := by rw [bacteria]
      _ ≥ 2             := by norm_num
  · -- inductive step
    calc bacteria (k + 1)
        = 2 * bacteria k - 1 := by rw [bacteria]
      _ ≥ 2 * 2 - 1          := by linarith
      _ ≥ 2                  := by norm_num

/-!
## Lemma 2: bacteria is strictly increasing
-/
lemma bacteria_strict_mono (n : ℕ) : bacteria n < bacteria (n + 1) := by
  have h : bacteria n ≥ 2 := bacteria_ge_two n
  calc bacteria n
      < 2 * bacteria n - 1 := by linarith
    _ = bacteria (n + 1)   := by rw [bacteria]

/-!
## Lemma 3: bacteria (n+1) is always odd
-/
lemma bacteria_odd (n : ℕ) : Odd (bacteria (n + 1)) := by
  simple_induction n with k IH
  · -- base case
    use 1
    norm_num [bacteria]
  · -- inductive step
    obtain ⟨x, hx⟩ := IH
    use 2 * x
    calc bacteria (k + 1 + 1)
        = 2 * bacteria (k + 1) - 1 := by rw [bacteria]
      _ = 2 * (2 * x + 1) - 1     := by rw [hx]
      _ = 2 * (2 * x) + 1         := by ring

/-!
## Lemma 4: bacteria n ≥ n + 2
-/
lemma bacteria_ge_n (n : ℕ) : bacteria n ≥ (n : ℤ) + 2 := by
  simple_induction n with k IH
  · -- base case
    norm_num [bacteria]
  · -- inductive step
    have hk : (0 : ℤ) ≤ k := by positivity
    rw [bacteria]
    push_cast
    linarith


/-!
## Lemma 5: bacteria n is always positive
-/
lemma bacteria_pos (n : ℕ) : bacteria n > 0 := by
  have h : bacteria n ≥ 2 := bacteria_ge_two n
  linarith

/-!
## Main Theorem: bacteria n = 2^n + 1
-/
theorem bacteria_eq (n : ℕ) : bacteria n = 2 ^ n + 1 := by
  simple_induction n with k IH
  · -- base case
    calc bacteria 0 = 2     := by rw [bacteria]
      _ = 2 ^ 0 + 1         := by norm_num
  · -- inductive step
    calc bacteria (k + 1)
        = 2 * bacteria k - 1   := by rw [bacteria]
      _ = 2 * (2 ^ k + 1) - 1 := by rw [IH]
      _ = 2 ^ (k + 1) + 1     := by ring


/-!
## Lemma 6: bacteria n ≥ 2^n
-/
lemma bacteria_ge_pow (n : ℕ) : bacteria n ≥ 2 ^ n := by
  have h := bacteria_eq n
  linarith
