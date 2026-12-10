import Target

/-!
Adapted from the TrureTuring contributors' DendriformClassificationRefutation:
https://github.com/the-omega-institute/trureturing/blob/79014b744538386e3b40035846aee52573d74892/D5/S0/Certificates/Algebra/DendriformClassificationRefutation.lean

The reused proof is licensed under Apache-2.0; the license is included in this
repository at docs/licenses/trureturing-Apache-2.0.txt.
Modifications: use the admitted DendriformTables definitions and establish the
exact negation of wishpool_target_prop. The mathematical disproof is due to the
TrureTuring contributors; the original lists are by Rakhimov and Bekbaev, and
the classification-checking question is Rikhsiboev's Problem 7.3.
-/

open DendriformTables

universe u
variable {K : Type u} [Field K]

private def e1 : Plane K := (1, 0)
private def e2 : Plane K := (0, 1)

private theorem e1_ne_zero : (e1 : Plane K) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg Prod.fst h)

private theorem e2_ne_zero : (e2 : Plane K) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg Prod.snd h)

private def model (K : Type u) [Field K] : Operations K :=
  operations ((1, 0, 0, 0), (1, -1, 0, 1), (0, 0, 0, 0), (-1, 1, 0, 0))

private theorem model_prec (x y : Plane K) :
    (model K).1 x y = (x.1 * y.1, x.1 * y.1 - x.1 * y.2 + x.2 * y.2) := by
  apply Prod.ext <;> simp [model, operations, fromRows, LinearMap.mk₂_apply, evalRow, sub_eq_add_neg]

private theorem model_succ (x y : Plane K) :
    (model K).2 x y = (0, -(x.1 * y.1) + x.1 * y.2) := by
  apply Prod.ext <;> simp [model, operations, fromRows, LinearMap.mk₂_apply, evalRow]

private theorem model_dendriform : IsDendriform (model K) := by
  intro x y z
  refine ⟨?_, ?_, ?_⟩ <;> apply Prod.ext <;>
    simp only [model_prec, model_succ, Prod.fst_add, Prod.snd_add] <;> ring

private theorem model_prec_nonzero : (model K).1 ≠ 0 := by
  intro h
  have hv := congrArg (fun p : Bilinear K => (p e2 e2).2) h
  simp [model_prec, e2] at hv

private theorem model_succ_nonzero : (model K).2 ≠ 0 := by
  intro h
  have hv := congrArg (fun p : Bilinear K => (p e1 e2).2) h
  simp [model_succ, e1, e2] at hv

private theorem model_square_zero (v : Plane K) (h : (model K).1 v v = 0) : v = 0 := by
  have ha : v.1 = 0 := eq_zero_of_mul_self_eq_zero (by
    simpa [model_prec] using congrArg Prod.fst h)
  have hb : v.2 = 0 := eq_zero_of_mul_self_eq_zero (by
    simpa [model_prec, ha] using congrArg Prod.snd h)
  exact Prod.ext ha hb

private theorem displayed_two_has_square_zero (i : LabelTwo K) :
    ∃ v : Plane K, v ≠ 0 ∧ (operations (tableTwo i)).1 v v = 0 := by
  cases i
  case d2 =>
    exact ⟨e1, e1_ne_zero, by simp [operations, tableTwo, fromRows, LinearMap.mk₂_apply, evalRow, e1]⟩
  all_goals
    exact ⟨e2, e2_ne_zero, by simp [operations, tableTwo, fromRows, LinearMap.mk₂_apply, evalRow, e2]⟩

private theorem no_isomorphic_label_two (i : LabelTwo K) :
    ¬ Isomorphic (model K) (operations (tableTwo i)) := by
  rintro ⟨f, hprec, _⟩
  obtain ⟨w, hw, hsquare⟩ := displayed_two_has_square_zero i
  obtain ⟨v, rfl⟩ := f.surjective w
  have h : f ((model K).1 v v) = f 0 :=
    (hprec v v).trans (hsquare.trans f.map_zero.symm)
  exact hw (by rw [model_square_zero v (f.injective h), f.map_zero])

private theorem tableTwo_incomplete (K : Type u) [Field K] :
    ¬ Classifies (tableTwo (K := K)) := by
  intro h
  obtain ⟨i, hi⟩ := h.2 (model K) model_dendriform model_prec_nonzero model_succ_nonzero
  exact no_isomorphic_label_two i hi

private theorem tableThree_unsound (K : Type u) [Field K] [CharP K 3] :
    ¬ Classifies (tableThree (K := K)) := by
  intro h
  have hleft := ((h.1 (.d5 1 (Or.inr rfl))).1 e1 e2 e2).1
  have hscalar : (0 : K) = 2 := by
    simpa [operations, tableThree, fromRows, LinearMap.mk₂_apply, evalRow, e1, e2] using
      congrArg Prod.snd hleft
  have htwo : (2 : K) ≠ 0 :=
    CharP.cast_ne_zero_of_ne_of_prime K (p := 3) (q := 2) Nat.prime_two (by decide)
  exact htwo hscalar.symm

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro (⟨F, field, _, correct⟩ | ⟨F, field, charThree, correct⟩)
  · exact @tableTwo_incomplete F field correct
  · exact @tableThree_unsound F field charThree correct
