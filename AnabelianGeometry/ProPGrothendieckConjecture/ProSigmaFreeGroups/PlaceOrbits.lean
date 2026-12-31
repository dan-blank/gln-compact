import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField

example : (∀ (k A B V : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    [Group V] (X : BranchedGaloisCover k A) (Y : BranchedGaloisCover k B) (j : X.KK →ₐ[k] Y.KK) (s : V →* A × B), IsOpen {a | ∃ v, (s v).1 = a} → (∀ b, ∃ v, (s v).2 = b) →
    (∀ z v, Y.af (s v).2 (j z) = j (X.af (s v).1 z)) → ∀ (x : Place k X.KK) (y : Place k Y.KK), y.1.comap (j : X.KK →+* Y.KK) = x.1 →
    (∀ b, y.1.comap (Y.af b : Y.KK →+* Y.KK) = y.1 → b = 1) → ∀ a, x.1.comap (X.af a : X.KK →+* X.KK) = x.1 → ∃ n, 0 < n ∧ a ^ n = 1) ↔ PlacesOverCuspsAreCusps := by
  constructor
  · intro H k _ _ _ A _ _ _ _ _ _ B _ _ _ _ _ _ V _ q0 q X Y j h1 h2 h3 x y a h4 h5 h6
    by_contra! e
    exact h5 (isOfFinOrder_iff_pow_eq_one.2 (H k A B V X Y j (q0.prod q) h1 h2 (fun z v => (h3 v z).symm) x y
      (SetLike.ext fun z => (h4 z).symm) (fun b hb => by_contra fun c => e b c fun z => (SetLike.ext_iff.1 hb z).symm) a
      (SetLike.ext fun z => (h6 z).symm)))
  · intro H k A B V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y j s h1 h2 h3 x y h4 h5 a h6
    refine isOfFinOrder_iff_pow_eq_one.1 (by_contra fun e => ?_)
    obtain ⟨f, c1, c2⟩ := H k A B V ((MonoidHom.fst A B).comp s) ((MonoidHom.snd A B).comp s) X Y j h1 h2 (fun v z => (h3 z v).symm) x y a
      (fun z => (SetLike.ext_iff.1 h4 z).symm) e fun z => (SetLike.ext_iff.1 h6 z).symm
    exact c1 (h5 f (SetLike.ext fun z => (c2 z).symm))
end ProPGrothendieck.ProSigmaFreeGroups
