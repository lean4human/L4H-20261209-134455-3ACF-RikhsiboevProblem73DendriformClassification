import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

universe u

variable {K : Type u} [Field K]

abbrev DendriformTables.Plane (K : Type u) := K × K
abbrev DendriformTables.Bilinear (K : Type u) [Field K] := DendriformTables.Plane K →ₗ[K] DendriformTables.Plane K →ₗ[K] DendriformTables.Plane K
abbrev DendriformTables.Operations (K : Type u) [Field K] := DendriformTables.Bilinear K × DendriformTables.Bilinear K
abbrev DendriformTables.Coefficients (K : Type u) := K × K × K × K
abbrev DendriformTables.Table (K : Type u) :=
  DendriformTables.Coefficients K × DendriformTables.Coefficients K × DendriformTables.Coefficients K × DendriformTables.Coefficients K

def DendriformTables.evalRow (row : DendriformTables.Coefficients K) (x y : DendriformTables.Plane K) : K :=
  row.1 * (x.1 * y.1) + row.2.1 * (x.1 * y.2) +
    row.2.2.1 * (x.2 * y.1) + row.2.2.2 * (x.2 * y.2)

def DendriformTables.fromRows (first second : DendriformTables.Coefficients K) : DendriformTables.Bilinear K :=
  LinearMap.mk₂ K (fun x y => (DendriformTables.evalRow first x y, DendriformTables.evalRow second x y))
    (by
      intro x y z
      apply Prod.ext
      · change DendriformTables.evalRow first (x.1 + y.1, x.2 + y.2) z = DendriformTables.evalRow first x z + DendriformTables.evalRow first y z
        dsimp [DendriformTables.evalRow]
        ring
      · change DendriformTables.evalRow second (x.1 + y.1, x.2 + y.2) z = DendriformTables.evalRow second x z + DendriformTables.evalRow second y z
        dsimp [DendriformTables.evalRow]
        ring)
    (by
      intro c x y
      apply Prod.ext
      · change DendriformTables.evalRow first (c * x.1, c * x.2) y = c * DendriformTables.evalRow first x y
        dsimp [DendriformTables.evalRow]
        ring
      · change DendriformTables.evalRow second (c * x.1, c * x.2) y = c * DendriformTables.evalRow second x y
        dsimp [DendriformTables.evalRow]
        ring)
    (by
      intro x y z
      apply Prod.ext
      · change DendriformTables.evalRow first x (y.1 + z.1, y.2 + z.2) = DendriformTables.evalRow first x y + DendriformTables.evalRow first x z
        dsimp [DendriformTables.evalRow]
        ring
      · change DendriformTables.evalRow second x (y.1 + z.1, y.2 + z.2) = DendriformTables.evalRow second x y + DendriformTables.evalRow second x z
        dsimp [DendriformTables.evalRow]
        ring)
    (by
      intro c x y
      apply Prod.ext
      · change DendriformTables.evalRow first x (c * y.1, c * y.2) = c * DendriformTables.evalRow first x y
        dsimp [DendriformTables.evalRow]
        ring
      · change DendriformTables.evalRow second x (c * y.1, c * y.2) = c * DendriformTables.evalRow second x y
        dsimp [DendriformTables.evalRow]
        ring)

def DendriformTables.operations (table : DendriformTables.Table K) : DendriformTables.Operations K :=
  (DendriformTables.fromRows table.1 table.2.1, DendriformTables.fromRows table.2.2.1 table.2.2.2)

def DendriformTables.IsDendriform (p : DendriformTables.Operations K) : Prop :=
  ∀ x y z : DendriformTables.Plane K,
    p.1 (p.1 x y) z = p.1 x (p.1 y z) + p.1 x (p.2 y z) ∧
    p.1 (p.2 x y) z = p.2 x (p.1 y z) ∧
    p.2 (p.1 x y) z + p.2 (p.2 x y) z = p.2 x (p.2 y z)

def DendriformTables.Isomorphic (p q : DendriformTables.Operations K) : Prop :=
  ∃ f : DendriformTables.Plane K ≃ₗ[K] DendriformTables.Plane K,
    (∀ x y : DendriformTables.Plane K, f (p.1 x y) = q.1 (f x) (f y)) ∧
    (∀ x y : DendriformTables.Plane K, f (p.2 x y) = q.2 (f x) (f y))

inductive DendriformTables.LabelTwo (K : Type u) [Field K] where
  | d1 (δ : K) (h : δ ≠ 0)
  | d2 (γ : K) (h : γ ≠ 0)
  | d3 | d4 | d5 | d6 | d7 | d8 | d9
  | d10 (δ : K) (h : δ = 0 ∨ δ = 1)
  | d11 | d12 | d13 | d14 | d15

-- Rows of A followed by rows of B, in journal order, pp. 916–917.
def DendriformTables.tableTwo : DendriformTables.LabelTwo K → DendriformTables.Table K
  | .d1 δ _ => ((0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0), (δ, 0, 0, 0))
  | .d2 γ _ => ((0, 0, 0, 1), (0, 0, 0, 0), (0, 0, 0, γ), (0, 0, 0, 0))
  | .d3 => ((0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0))
  | .d4 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 0, 1, 0))
  | .d5 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 1, 0, 0))
  | .d6 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 1, 1, 0))
  | .d7 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 0, 1, 0))
  | .d8 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 1, 0, 0))
  | .d9 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 0, 1, 1))
  | .d10 δ _ => ((0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0), (0, 1, 0, δ))
  | .d11 => ((0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0), (0, 0, 0, 0))
  | .d12 => ((0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 0), (0, 1, 0, 0))
  | .d13 => ((1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 1))
  | .d14 => ((1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 0))
  | .d15 => ((0, 0, 1, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1))

inductive DendriformTables.LabelThree (K : Type u) [Field K] where
  | d1 (δ : K) (h : δ ≠ 0)
  | d2 | d3 | d4
  | d5 (δ : K) (h : δ = 0 ∨ δ = 1)
  | d6 | d7 | d8 | d9 | d10 | d11 | d12 | d13 | d14 | d15

-- Rows of A followed by rows of B, in journal order, pp. 917–918.
def DendriformTables.tableThree : DendriformTables.LabelThree K → DendriformTables.Table K
  | .d1 δ _ => ((0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0), (δ, 0, 0, 0))
  | .d2 => ((0, 0, 0, 0), (0, 1, 0, 0), (2, 0, 0, 0), (0, 2, 0, 0))
  | .d3 => ((0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0), (0, 1, 0, 1))
  | .d4 => ((0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0), (0, 0, 0, 0))
  | .d5 δ _ => ((0, 0, 0, 0), (0, 2, 1, 0), (1, 0, 0, 0), (0, 1, 0, δ))
  | .d6 => ((1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 1))
  | .d7 => ((1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 0))
  | .d8 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (0, 0, 1, 0))
  | .d9 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (0, 2, 0, 1))
  | .d10 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (0, 2, 1, 0))
  | .d11 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (0, 0, 1, 1))
  | .d12 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (1, 0, 1, 0))
  | .d13 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (1, 2, 0, 0))
  | .d14 => ((0, 0, 1, 0), (0, 0, 1, 0), (1, 0, 2, 0), (0, 1, 0, 2))
  | .d15 => ((2, 0, 1, 1), (1, 1, 2, 0), (2, 2, 1, 1), (2, 2, 1, 1))

/-- All allowed entries are dendriform pairs with both products nonzero,
and every such pair is isomorphic to an allowed entry. -/
def DendriformTables.Classifies {Label : Type u} (table : Label → DendriformTables.Table K) : Prop :=
  (∀ i : Label,
    let q := DendriformTables.operations (table i)
    DendriformTables.IsDendriform q ∧ q.1 ≠ 0 ∧ q.2 ≠ 0) ∧
  (∀ p : DendriformTables.Operations K, DendriformTables.IsDendriform p → p.1 ≠ 0 → p.2 ≠ 0 →
    ∃ i : Label, DendriformTables.Isomorphic p (DendriformTables.operations (table i)))

/-- Rikhsiboev, Problem 7.3. Does either printed list give valid and exhaustive
representatives over even one field of its indicated characteristic? -/
def wishpool_target_prop : Prop :=
  (∃ (F : Type) (field : Field F), letI := field; CharP F 2 ∧
    DendriformTables.Classifies (DendriformTables.tableTwo (K := F))) ∨
  (∃ (F : Type) (field : Field F), letI := field; CharP F 3 ∧
    DendriformTables.Classifies (DendriformTables.tableThree (K := F)))
