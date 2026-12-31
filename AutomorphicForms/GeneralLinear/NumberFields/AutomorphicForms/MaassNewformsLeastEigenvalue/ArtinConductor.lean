import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.SwanExponent
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Lemmas

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.MainTheorems₃ GeneralLinearForms.Main.Top
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full)
namespace Artin

theorem trace_pow {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] (A : W →ₗ[ℂ] W) (k : ℕ) : LinearMap.trace ℂ W (A ^ k) = (A.charpoly.roots.map (· ^ k)).sum := by
  let b := Module.finBasis ℂ W
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.toMatrix_pow, GaussianFoundations.Motives.Induction.trace_pow, LinearMap.charpoly_toMatrix]

theorem irr_conj {G G' : Type} {d : ℕ} {r : G → GL (Fin d) ℂ} {r' : G' → GL (Fin d) ℂ} (P : GL (Fin d) ℂ) (h : IsIrreducible r) (e : ∀ g, ∃ g', r' g' = P * r g * P⁻¹) :
    IsIrreducible r' := fun V hV => by
  have s : Function.Surjective P.val.toLin' := fun x => ⟨P⁻¹.val *ᵥ x, by simp⟩
  rw [← Submodule.map_comap_eq_of_surjective s V]
  refine (h (V.comap P.val.toLin') fun g x m => ?_).imp (fun k => by rw [k, Submodule.map_bot]) fun k => by rw [k, Submodule.map_top, LinearMap.range_eq_top.2 s]
  obtain ⟨g', k⟩ := e g
  simpa [k] using hV g' _ m

theorem exists_unitary {G : Type} [Group G] [Finite G] {d : ℕ} (r : G →* GL (Fin d) ℂ) : ∃ (u : G →* UnitaryMatrixGroup₂ d) (P : GL (Fin d) ℂ), ∀ g, (u g).val = (P * r g * P⁻¹).val := by
  obtain ⟨P, hP⟩ := unitarization_by_averaging _ d r (Set.toFinite _)
  exact ⟨((Units.coeHom _).comp ((MulAut.conj P).toMonoidHom.comp r)).codRestrict _ hP, P, fun _ => rfl⟩

theorem exists_normal (M : Type) [Field M] [NumberField M] : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra M E), IsGalois ℚ E :=
  ⟨IntermediateField.normalClosure ℚ M (AlgebraicClosure M), inferInstance, .of_module_finite ℚ _, inferInstance, inferInstance⟩

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] {d : ℕ}
theorem fits_comp {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra M E] [IsScalarTower K M E] [Normal K M] {r : Gal(M/K) →* UnitaryMatrixGroup₂ d} {v a} (h : Fits r v a) :
    Fits (r.comp (AlgEquiv.restrictNormalHom (K₁ := E) M)) v a := fun Q hQ g => by
  have k {n} (x : IsFr Q n g) : IsFr (Q.under (𝓞 M)) n (AlgEquiv.restrictNormalHom M g) := fun y => Ideal.mem_comap.2 (by
    rw [map_sub, map_pow, show algebraMap _ (𝓞 E) (AlgEquiv.restrictNormalHom M g • y) = g • algebraMap _ _ y from RingOfIntegers.ext (g.restrictNormal_commutes M y)]
    exact x _)
  exact (h (Q.under (𝓞 M)) (hQ ▸ IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under _)) _).imp (· ∘ k) (· ∘ k)

theorem mem_lower {Q : Pl E} {σ : Gal(E/K)} : σ ∈ lower K Q 0 ↔ IsFr Q 1 σ := by simp [lower, IsFr]

theorem roots_eq [IsGalois K E] (r : Gal(E/K) →* GL (Fin d) ℂ) {Q : Pl E} {n : ℕ} (n0 : 0 < n) {β : Multiset ℂ} (b0 : 0 ∉ β)
    (fa : ∀ (j : ℕ) (C : Finset Gal(E/K)), 0 < j → (∀ σ, σ ∈ C ↔ IsFr Q (n ^ j) σ) → C.card * FunctorialLifts₂.ps j β = ∑ σ ∈ C, (r σ).val.trace) {g : Gal(E/K)} (fr : IsFr Q n g) :
    ∃ h : ∀ w ∈ fixed r Q 0, (r g).val.toLin' w ∈ fixed r Q 0, ((r g).val.toLin'.restrict h).charpoly.roots = β := by
  have F := s_fr K E
  have h : ∀ w ∈ fixed r Q 0, (r g).val.toLin' w ∈ fixed r Q 0 := fun w m => (Lower.mem_fixed r Q 0 _).2 fun τ => by
    have p := F.pow Q _ g (orderOf g - 1) n0 fr
    rw [show g ^ (orderOf g - 1) = g⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one])] at p
    conv_rhs => rw [← (Lower.mem_fixed r Q 0 _).1 m ⟨_, mem_lower.2 (F.div Q _ _ _ (F.mul Q _ 1 _ τ (pow_pos n0 _) p (mem_lower.1 τ.2)) (by rwa [mul_one]))⟩]
    simp [← mul_assoc]
  refine ⟨h, vandermonde_moment_uniqueness.2 _ _ (fun z => (Multiset.mem_add.1 z).elim (fun z => ?_) b0) fun j j0 => ?_⟩
  · obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ 0).2 (Polynomial.isRoot_of_mem_roots z)).exists_hasEigenvector
    exact hv.2 (by simpa using congr((r g)⁻¹.val *ᵥ ($hv.apply_eq_smul).val))
  have p := F.pow Q _ g j n0 fr
  have := fa j (Finset.univ.map ⟨fun τ : lower K Q 0 => τ * g ^ j, fun _ _ h => Subtype.ext (mul_right_cancel h)⟩) j0 fun x => by
    rw [Finset.mem_map]
    exact ⟨fun ⟨τ, _, h⟩ => h ▸ one_mul (n ^ j) ▸ F.mul Q 1 _ _ _ one_pos (mem_lower.1 τ.2) p,
      fun h => ⟨⟨_, mem_lower.2 (F.div Q _ _ _ h p)⟩, Finset.mem_univ _, inv_mul_cancel_right _ _⟩⟩
  rw [Finset.card_map, Finset.sum_map, Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne') (.trans ?_ this.symm)
  rw [← trace_pow, Module.End.pow_restrict]
  simp only [← toLin'_pow]
  exact (ClassicalNewforms.SwanExponentTraces.sum_trace _ (Lower.mem_fixed r Q 0) _ _).symm.trans (Finset.sum_congr rfl fun τ _ => by
    rw [trace_mul_comm]; exact congrArg (·.val.trace) (by rw [← map_pow, ← map_mul] : r τ * r g ^ j = r (τ * g ^ j)))

variable [AdeleTopologyProperties K] {m : ℕ} {F : CuspEigenformOfRank K m} {𝔠 : Pl K →₀ ℕ} {β : Sys K} {w : Pl K → ℂ}
end Artin
open Artin

end GeneralLinearForms.Least
