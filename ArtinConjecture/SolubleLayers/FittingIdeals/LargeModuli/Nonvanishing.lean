import ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.AuxiliarySets
import ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.ResidualConstituents
import ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Nonvanishing
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
noncomputable section
namespace ArtinSoluble.R.Moduli
open Setting Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {S T : Set (Place p)} {E : ImagQuad p}

theorem zpFinite_proPClassGroup₂ {K : LimitField p} (h : IsPrimeSet K S) : IsFiniteZpModule p (Cl K.toSubgroup S) :=
  ⟨Fact.out, inferInstance, inferInstance, inferInstance, fun U g => (Cl.exists_pow_mem U).imp fun _ e => e g,
    (Cl.fg h).imp fun _ e => dense_iff_closure_eq.2 (congrArg SetLike.coe e)⟩

abbrev ClassGroupIwasawaAlgebra (S : Set (Place p)) : Type := Iwasawa (ZMod p) (Cl D.K.toSubgroup S)

def tw (S : Set (Place p)) (k : ℕ) : D.GK →* (ClassGroupIwasawaAlgebra D S)ˣ :=
  (univChar (ZMod p) _).comp (toCl D.K.toSubgroup S).toMonoidHom * D.ωK _ ^ k

theorem coe_tw (k : ℕ) (g : D.GK) : (tw D S k g : ClassGroupIwasawaAlgebra D S) = of _ (toCl _ S g) * ((D.ω g : ℤ) : ClassGroupIwasawaAlgebra D S) ^ k := by
  simp [tw]

theorem tw_mod (k : ℕ) : tw D S k = tw D S (k % 2) := by
  ext g
  simp only [coe_tw, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, ← Int.units_pow_eq_pow_mod_two]

theorem isLocallyConstant_ω : IsLocallyConstant fun g : D.GK => D.ω g :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨{g | (x : 𝔾 p)⁻¹ * g ∈ D.Kω}, D.Kω.isOpen.preimage (by fun_prop),
    by simp, fun g hg => by
      have := (D.mem_Kω.1 hg).2
      rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this⟩

theorem ω_inertia {g : D.GK} (hg : g ∈ inertiaOff D.K.toSubgroup S) : D.ω g = 1 :=
  hg.elim fun w h => (D.mem_Kω.1 (D.K1_le_Kω (D.K1_unram w ⟨h.2, D.K_le_F g.2⟩))).2

theorem primitive_iff {k G : Type} [Field k] [CommGroup G] [TopologicalSpace G] {θ : Iwasawa k G} :
    IsPrimitive θ ↔ ¬ IsNilpotent θ := (IsNilpotent.map_iff (mapCoeff_injective (residue k).injective)).not

theorem primitive_prod {k G σ : Type} [Field k] [CharP k p] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [Fintype σ]
    {θ : σ → Iwasawa k G} (h : ∀ i, IsPrimitive (θ i)) : IsPrimitive (∏ i, θ i) :=
  Finset.prod_induction _ _ (fun _ _ a b => isPrimitive_mul.2 ⟨a, b⟩) (.of_isUnit isUnit_one) fun i _ => h i

theorem primitive_of_dvd {A G : Type} [CommRing A] [IsLocalRing A] [CommGroup G] [TopologicalSpace G]
    {θ θ' : Iwasawa A G} (h : θ ∣ θ') (h' : IsPrimitive θ') : IsPrimitive θ := fun ⟨n, e⟩ =>
  h' ⟨n, zero_dvd_iff.1 (e ▸ pow_dvd_pow_of_dvd (map_dvd _ h) n)⟩

section
variable [IsFiniteZpModule p (Cl D.K.toSubgroup S)]

theorem isRep_twist {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : MatRep D.GK ι (ClassGroupIwasawaAlgebra D S)} (h : ρ.IsRep (ClassGroupIwasawaAlgebra D S) S) (k : ℕ) :
    (ρ.twist (tw D S k)).IsRep (ClassGroupIwasawaAlgebra D S) S := by
  refine h.twist ?_ fun g hg => Units.ext ?_
  · have : IsCont (ClassGroupIwasawaAlgebra D S) fun x => (univChar (ZMod p) (Cl D.K.toSubgroup S) x : ClassGroupIwasawaAlgebra D S) := isCont_char_iff.2 fun n => by
      obtain ⟨U, hU⟩ := adicCont_univChar (Cl D.K.toSubgroup S) _ (PComplete.mem_maximalIdeal p (ZMod p)) n
      rw [maximalIdeal_eq]
      exact Filter.mem_of_superset U.mem_nhds_one hU
    exact ((this.comp (toCl _ S).continuous).mul (.of_isLocallyConstant
      ((isLocallyConstant_ω D).comp fun u => ((u : ℤ) : ClassGroupIwasawaAlgebra D S) ^ k))).congr fun g => (coe_tw D k g).symm
  · rw [coe_tw, ω_inertia D hg, ← cl_coe, cl_eq_one_of_mem_I hg.choose_spec.1 hg.choose_spec.2]; simp

theorem isRep_tw (k : ℕ) : (MatRep.ofChar (tw D S k)).IsRep (ClassGroupIwasawaAlgebra D S) S :=
  isRep_twist D (.one (PComplete.mem_maximalIdeal p _)) k

theorem isRep_vbarUniversalTwist (hS : pPlaces p ⊆ S) (k : ℕ) : (D.VbarUniversalTwist (ZMod p) S k).IsRep (ClassGroupIwasawaAlgebra D S) S :=
  isRep_twist D (D.V_isRep 1 (PComplete.mem_maximalIdeal p _) (by simp) hS) k
end

def Nonzero (E : ImagQuad p) (k : ℕ) (S : Set (Place p)) : Prop :=
  IsPrimitive ((MatRep.ofChar (tw D S k)).SelmerDeterminant (ClassGroupIwasawaAlgebra D S) E S)

variable {D}

theorem Nonzero.mono {k : ℕ} (h : Nonzero D E k S) (hE : D.K ≤ E.E) (hS : IsLevel D.K S) (hT : D.IsGoodModulus T)
    (hST : S ⊆ T) : Nonzero D E k T := by
  have := zpFinite_proPClassGroup₂ hS.toIsPrimeSet
  have := zpFinite_proPClassGroup₂ hT.toIsPrimeSet
  have : CA.IsCNL (ClassGroupIwasawaAlgebra D S) := {}
  let π := Cl.map (le_refl D.K.toSubgroup) hST
  have h1 := (isRep_tw D (S := T) k).selmerDetGenerator_localHom (.xi hE hT.toIsLevel) (push (ZMod p) π : ClassGroupIwasawaAlgebra D T →+* ClassGroupIwasawaAlgebra D S)
  rw [show (MatRep.ofChar (tw D T k)).map (push (ZMod p) π : ClassGroupIwasawaAlgebra D T →+* ClassGroupIwasawaAlgebra D S) = .ofChar (tw D S k) by
    ext g i j
    have : π (toCl _ T g) = toCl _ S g := by simpa using Cl.map_cl le_rfl hST g.2
    simp [coe_tw, this]] at h1
  obtain ⟨n, v, hv⟩ := (hT.toIsPrimeSet.diff hS.stable).exists_reps
  choose φ hφ using fun i => Place.exists_isFrob D.K (v i)
  have h2 := Selmer.span_Xi_level D.p_ne_two hE hS hT.toIsLevel hST (isRep_tw D k) hv (φ := fun i => ⟨φ i, (hφ i).1⟩) hφ
  refine IsPrimitive.of_push π (primitive_of_dvd (h1.symm.dvd.trans (Ideal.span_singleton_le_span_singleton.1 h2.ge))
    (isPrimitive_mul.2 ⟨primitive_prod fun i => ?_, h⟩))
  have hp : v i ∉ pPlaces p := fun e => (hv.mem i).2 (hS.pPlaces_subset e)
  obtain ⟨_, hg⟩ := (D.good_iff hp (hφ i)).1 (hT.good _ (hv.mem i).1 hp)
  have := isPrimitive_aeval (A := ZMod p) (g := toCl D.K.toSubgroup S ⟨φ i, (hφ i).1⟩)
    (fun e => not_isOfFinOrder_of_isMulTorsionFree hg ((D.clToΓ hS.pPlaces_subset).toMonoidHom.isOfFinOrder e))
    (P := 1 - .X * .C (((D.ω (φ i) : ℤ) : ZMod p) ^ k))
    (Polynomial.map_ne_zero fun e => by simpa using congrArg (Polynomial.eval 0) e)
  simpa [coe_tw] using this

variable (D)

end ArtinSoluble.R.Moduli
