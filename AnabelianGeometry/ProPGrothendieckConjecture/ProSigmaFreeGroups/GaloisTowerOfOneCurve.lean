import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)

example (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] (r : ℕ) :
    (∀ (T : BranchedGaloisCover k Q) (_ : k →+* Qb p) (Z : OpenNormalSubgroup Q → IntermediateField k T.KK) (K1 : IntermediateField k T.KK), IsFreeProSigmaOfRank p P Q r →
      (∀ V W, V ≤ W → ∀ z ∈ Z W, z ∈ Z V) → (∀ V d, Set.MapsTo (T.af d) (Z V) (Z V)) → (∀ L, K1 ≤ L ↔ ∀ V, Z V ≤ L) →
      (∀ V, ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (U : BranchedGaloisCover k F) (θ : U.KK →ₐ[k] T.KK) (q : V.toSubgroup →* F),
        (IsTopologicalGroup F ∧ CompactSpace F ∧ T2Space F ∧ TotallyDisconnectedSpace F) ∧ (∀ y, y ∈ Z V ↔ ∃ z, θ z = y) ∧
        (∀ z v hv, T.af v (θ z) = θ (U.af (q ⟨v, hv⟩) z)) ∧ ProfiniteSurfaceGroupLocal.Up p _ q ∧ Max U (V.toSubgroup.index * (r - 1) + 1)) →
      ∃ (T1 : BranchedGaloisCover k Q) (i : T1.KK →ₐ[k] T.KK), (∀ y, y ∈ K1 ↔ ∃ z, i z = y) ∧ (∀ z d, T.af d (i z) = i (T1.af d z)) ∧ Max T1 r) ↔ ProSigmaFreeGroups.GaloisProSigmaFreeSolutionOfFamily p P k Q r := by
  constructor
  · rintro H fq ⟨ι⟩ T Z ⟨a, b⟩
    obtain ⟨T1, i, x, y, z⟩ := H T ι Z _ fq (fun _ _ h _ o => a h o) (fun V d => (b V).1 d) (fun _ => iSup_le_iff) fun V =>
      let ⟨F, _, _, i1, i2, i3, i4, q, U, θ, c, d, e, f⟩ := (b V).2
      ⟨F, _, _, U, θ, q, ⟨i1, i2, i3, i4⟩, fun _ => e ▸ Iff.rfl, fun z v hv => (f ⟨v, hv⟩ z).symm, c, d⟩
    exact ⟨T1, i, z, fun d w => (y w d).symm, SetLike.ext fun w => (x w).symm⟩
  · intro H T ι Z K1 fq a b c d
    obtain rfl : K1 = ⨆ V, Z V := eq_of_forall_ge_iff fun L => (c L).trans iSup_le_iff.symm
    obtain ⟨T1, i, x, y, z⟩ := H fq ⟨ι⟩ T Z ⟨fun V W h => a V W h, fun V => ⟨fun s => b V s,
      let ⟨F, _, _, U, θ, q, ⟨i1, i2, i3, i4⟩, e, f, g, h⟩ := d V
      ⟨F, _, _, i1, i2, i3, i4, q, U, θ, g, h, SetLike.ext fun w => (e w).symm, fun v w => (f w v v.2).symm⟩⟩⟩
    exact ⟨T1, i, fun _ => z ▸ Iff.rfl, fun w s => (y s w).symm, x⟩
end ProPGrothendieck.ProSigmaFreeGroups
