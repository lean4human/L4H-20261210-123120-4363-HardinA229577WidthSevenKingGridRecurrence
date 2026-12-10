import Mathlib

inductive HardinA229577Bond (n k : ℕ)
  | horizontal (i : Fin n) (j : Fin (k - 1))
  | vertical (i : Fin (n - 1)) (j : Fin k)
  | diagonal (i : Fin (n - 1)) (j : Fin (k - 1))
  | antidiagonal (i : Fin (n - 1)) (j : Fin (k - 1))

def hardinA229577Left {m : ℕ} (i : Fin (m - 1)) : Fin m :=
  ⟨i.val, by have h := i.isLt; omega⟩

def hardinA229577Right {m : ℕ} (i : Fin (m - 1)) : Fin m :=
  ⟨i.val + 1, by have h := i.isLt; omega⟩

/-- These four orientations list each bond of the rectangle once. -/
def hardinA229577Mono {n k : ℕ} (f : Fin n × Fin k → Fin 4) :
    HardinA229577Bond n k → Prop
  | .horizontal i j => f (i, hardinA229577Left j) = f (i, hardinA229577Right j)
  | .vertical i j => f (hardinA229577Left i, j) = f (hardinA229577Right i, j)
  | .diagonal i j =>
      f (hardinA229577Left i, hardinA229577Left j) =
        f (hardinA229577Right i, hardinA229577Right j)
  | .antidiagonal i j =>
      f (hardinA229577Left i, hardinA229577Right j) =
        f (hardinA229577Right i, hardinA229577Left j)

/-- Every smaller colour already appears earlier in the row-major word. -/
def hardinA229577Canonical {n k : ℕ} (f : Fin n × Fin k → Fin 4) : Prop :=
  let word : Fin (n * k) → Fin 4 := fun t => f (finProdFinEquiv.symm t)
  ∀ i b, b < word i → ∃ j, j < i ∧ word j = b

noncomputable def hardinA229577Count (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin n × Fin k → Fin 4 =>
    (∃! e, hardinA229577Mono f e) ∧ hardinA229577Canonical f).card

/-- The empirical recurrence in the first FORMULA item of OEIS A229577. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 7 < n →
    (hardinA229577Count n 7 : ℤ) =
      6 * (hardinA229577Count (n - 1) 7 : ℤ) -
        13 * (hardinA229577Count (n - 2) 7 : ℤ) +
        12 * (hardinA229577Count (n - 3) 7 : ℤ) -
        4 * (hardinA229577Count (n - 4) 7 : ℤ)
