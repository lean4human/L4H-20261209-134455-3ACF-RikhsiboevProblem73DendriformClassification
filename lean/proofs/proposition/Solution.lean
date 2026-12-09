-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S0.Certificates.Algebra.DendriformClassificationRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  refine D5.S0.Certificates.Algebra.DendriformClassificationRefutation.result ?_
  unfold D5.S0.Certificates.Algebra.DendriformClassificationRefutation.claim
  unfold wishpool_target_prop at h
  rcases h with ⟨F, field, charTwo, correct⟩ | ⟨F, field, charThree, correct⟩
  · letI : Field F := field
    refine Or.inl ⟨F, field, charTwo, ?_⟩
    intro p hp hprec hsucc
    unfold DendriformTables.Classifies at correct
    obtain ⟨i, hi⟩ := correct.2 p hp hprec hsucc
    cases i with
    | d1 δ hδ => exact ⟨.d1 δ hδ, hi⟩
    | d2 γ hγ => exact ⟨.d2 γ hγ, hi⟩
    | d3 => exact ⟨.d3, hi⟩
    | d4 => exact ⟨.d4, hi⟩
    | d5 => exact ⟨.d5, hi⟩
    | d6 => exact ⟨.d6, hi⟩
    | d7 => exact ⟨.d7, hi⟩
    | d8 => exact ⟨.d8, hi⟩
    | d9 => exact ⟨.d9, hi⟩
    | d10 δ hδ => exact ⟨.d10 δ hδ, hi⟩
    | d11 => exact ⟨.d11, hi⟩
    | d12 => exact ⟨.d12, hi⟩
    | d13 => exact ⟨.d13, hi⟩
    | d14 => exact ⟨.d14, hi⟩
    | d15 => exact ⟨.d15, hi⟩
  · letI : Field F := field
    refine Or.inr ⟨F, field, charThree, ?_⟩
    unfold DendriformTables.Classifies at correct
    intro i
    cases i with
    | d1 δ hδ => exact (correct.1 (.d1 δ hδ)).1
    | d2 => exact (correct.1 (.d2)).1
    | d3 => exact (correct.1 (.d3)).1
    | d4 => exact (correct.1 (.d4)).1
    | d5 δ hδ => exact (correct.1 (.d5 δ hδ)).1
    | d6 => exact (correct.1 (.d6)).1
    | d7 => exact (correct.1 (.d7)).1
    | d8 => exact (correct.1 (.d8)).1
    | d9 => exact (correct.1 (.d9)).1
    | d10 => exact (correct.1 (.d10)).1
    | d11 => exact (correct.1 (.d11)).1
    | d12 => exact (correct.1 (.d12)).1
    | d13 => exact (correct.1 (.d13)).1
    | d14 => exact (correct.1 (.d14)).1
    | d15 => exact (correct.1 (.d15)).1
