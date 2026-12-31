import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k : ℕ} {d σ : Y.Q} {V V' : ValuationSubring T.KK} {C : Subfield L.K}
variable {U U' : Subgroup Y.Q} {y y' : T.KK} {R R' : Set (ValuationSubring T.KK)} {a : ℕ}
theorem mem_fixedField_of_le₄ (h : U ≤ U') (o : y ∈ fx (Qb p) T.af U') : y ∈ fx (Qb p) T.af U := tower_mem_fixedField_iff₂.2 fun u hu => tower_mem_fixedField_iff₂.1 o u (h hu)
theorem IsUnramifiedAtPlace₂.mul (h : IsUnramifiedAtPlace T y V) (h' : IsUnramifiedAtPlace T y' V) : IsUnramifiedAtPlace T (y * y') V := fun d o => by rw [map_mul, h d o, h' d o]
theorem conjugatePlaces_trans {W} (h : PlaceRelationOverLayer T U V V') (h' : PlaceRelationOverLayer T U V' W) : PlaceRelationOverLayer T U V W := h.elim fun u o => h'.elim fun u' o' => ⟨u' * u, mul_mem o'.1 o.1, by rw [translate_mul_eq_translate_translate, o.2, o'.2]⟩
theorem conjugatePlaces_mono (l : U ≤ U') (h : PlaceRelationOverLayer T U V V') : PlaceRelationOverLayer T U' V V' := h.imp fun _ o => ⟨l o.1, o.2⟩
theorem HasRootsUnramifiedOffOrbits.mono {U₁ U₂} (h : HasRootsUnramifiedOffOrbits T U U' R y) (l : U₁ ≤ U) (o : ∀ W ∈ R, ∃ W' ∈ R', PlaceRelationOverLayer T U₂ W' W) (l' : U' ≤ U₂) : HasRootsUnramifiedOffOrbits T U₁ U₂ R' y :=
  ⟨h.1, mem_fixedField_of_le₄ l h.2.1, fun V pl => (h.2.2 V pl).imp_right fun ⟨W, m, c⟩ => (o W m).imp fun _ q => ⟨q.1, conjugatePlaces_trans q.2 (conjugatePlaces_mono l' c)⟩⟩
theorem HasRootsUnramifiedOffOrbits.mul (h : HasRootsUnramifiedOffOrbits T U U' R y) (h' : HasRootsUnramifiedOffOrbits T U U' R y') : HasRootsUnramifiedOffOrbits T U U' R (y * y') :=
  ⟨mul_ne_zero h.1 h'.1, mul_pow y y' p ▸ mul_mem h.2.1 h'.2.1, fun V pl => (h.2.2 V pl).elim (fun o => (h'.2.2 V pl).imp_left (IsUnramifiedAtPlace₂.mul o)) .inr⟩
variable {f g : ℕ → T.KK}
end ProPGrothendieck.CurveTowers.U.M
