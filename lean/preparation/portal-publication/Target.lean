import Mathlib

/-- A binary presentation of a cotree, with a vertex label at each leaf. -/
inductive MannaMandalTuraCographAdjacencyIntegrality.Cotree (V : Type) where
  | leaf (v : V)
  | union (left right : MannaMandalTuraCographAdjacencyIntegrality.Cotree V)
  | join (left right : MannaMandalTuraCographAdjacencyIntegrality.Cotree V)

def MannaMandalTuraCographAdjacencyIntegrality.Cotree.leaves {V : Type} :
    MannaMandalTuraCographAdjacencyIntegrality.Cotree V → List V
  | .leaf v => [v]
  | .union left right =>
      MannaMandalTuraCographAdjacencyIntegrality.Cotree.leaves left ++
        MannaMandalTuraCographAdjacencyIntegrality.Cotree.leaves right
  | .join left right =>
      MannaMandalTuraCographAdjacencyIntegrality.Cotree.leaves left ++
        MannaMandalTuraCographAdjacencyIntegrality.Cotree.leaves right

def MannaMandalTuraCographAdjacencyIntegrality.Cotree.adj {V : Type} :
    MannaMandalTuraCographAdjacencyIntegrality.Cotree V → V → V → Prop
  | .leaf _, _, _ => False
  | .union left right, u, v =>
      MannaMandalTuraCographAdjacencyIntegrality.Cotree.adj left u v ∨
        MannaMandalTuraCographAdjacencyIntegrality.Cotree.adj right u v
  | .join left right, u, v =>
      MannaMandalTuraCographAdjacencyIntegrality.Cotree.adj left u v ∨
        MannaMandalTuraCographAdjacencyIntegrality.Cotree.adj right u v ∨
        (u ∈ left.leaves ∧ v ∈ right.leaves) ∨
        (u ∈ right.leaves ∧ v ∈ left.leaves)

def MannaMandalTuraCographAdjacencyIntegrality.Cotree.represents {V : Type}
    (tree : MannaMandalTuraCographAdjacencyIntegrality.Cotree V) (G : SimpleGraph V) : Prop :=
  tree.leaves.Nodup ∧ (∀ v, v ∈ tree.leaves) ∧
    (∀ u v, G.Adj u v ↔ tree.adj u v)

/-- The integer polynomial pair computed from the cotree labels. -/
noncomputable def MannaMandalTuraCographAdjacencyIntegrality.Cotree.polynomials {V : Type} :
    MannaMandalTuraCographAdjacencyIntegrality.Cotree V → Polynomial ℤ × Polynomial ℤ
  | .leaf _ => (Polynomial.X, 1)
  | .union left right =>
      let (p₁, q₁) := MannaMandalTuraCographAdjacencyIntegrality.Cotree.polynomials left
      let (p₂, q₂) := MannaMandalTuraCographAdjacencyIntegrality.Cotree.polynomials right
      (p₁ * p₂, q₁ * p₂ + p₁ * q₂)
  | .join left right =>
      let (p₁, q₁) := MannaMandalTuraCographAdjacencyIntegrality.Cotree.polynomials left
      let (p₂, q₂) := MannaMandalTuraCographAdjacencyIntegrality.Cotree.polynomials right
      (p₁ * p₂ - q₁ * q₂, q₁ * p₂ + p₁ * q₂ + 2 * q₁ * q₂)

noncomputable def MannaMandalTuraCographAdjacencyIntegrality.integerRootBoundPolynomial (n : ℕ) :
    Polynomial ℤ :=
  let bound : ℤ := (n : ℤ) - 1
  (Finset.prod (Finset.Icc (-bound) bound)
    (fun k => Polynomial.X - Polynomial.C k)) ^ n

noncomputable def MannaMandalTuraCographAdjacencyIntegrality.adjacencyMatrix {n : ℕ}
    (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun u v => if G.Adj u v then 1 else 0

def MannaMandalTuraCographAdjacencyIntegrality.adjacencyIntegral {n : ℕ}
    (G : SimpleGraph (Fin n)) : Prop :=
  ∀ lam : ℝ, (∃ v : Fin n → ℝ, v ≠ 0 ∧
      (MannaMandalTuraCographAdjacencyIntegrality.adjacencyMatrix G).mulVec v = lam • v) →
    ∃ k : ℤ, lam = (k : ℝ)

/-- Open Problem 14.1, first sentence, in recursive cotree form. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
    IsEmpty (SimpleGraph.Embedding (SimpleGraph.pathGraph 4) G) →
    (MannaMandalTuraCographAdjacencyIntegrality.adjacencyIntegral G ↔
      ∃ tree : MannaMandalTuraCographAdjacencyIntegrality.Cotree (Fin n),
        tree.represents G ∧
          tree.polynomials.1 ∣ MannaMandalTuraCographAdjacencyIntegrality.integerRootBoundPolynomial n)
