import ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.LocalIdeles
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.LocalIdeleConjugation
open AutomorphicRepresentationsGL (ev abF)
open AdelicSymplecticBasics (Fv toV)
open ArtinGalois.AutZ
variable {K : Type} [Field K] [NumberField K]

def prF (x : Kˣ) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := Units.map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)).toMonoidHom x

theorem rat_split (x : Kˣ) : Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom x =
    ofInf (Units.map (algebraMap K (InfiniteAdeles₂ K)).toMonoidHom x) * ofFin (prF x) :=
  Units.ext (Prod.ext (mul_one _).symm (one_mul _).symm)

theorem ofFin_mul (a b : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : ofFin (a * b) = ofFin a * ofFin b :=
  map_mul (Units.map (MonoidHom.inr (InfiniteAdeles₂ K) (FiniteAdeles₇ K))) a b
theorem ofFin_one : ofFin (1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) = (1 : (RamanujanSelberg.Ad K)ˣ) := map_one (Units.map (MonoidHom.inr (InfiniteAdeles₂ K) (FiniteAdeles₇ K)))

def muF (χ : HeckeCharacter₂ K) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* ℂˣ where
  toFun y := χ.χ (ofFin y)
  map_one' := by rw [ofFin_one, map_one]
  map_mul' a b := by rw [ofFin_mul, map_mul]

theorem ofFin_cont : Continuous (ofFin (K := K)) := Continuous.units_map _ (continuous_const.prodMk continuous_id)
theorem locId_eq (w : RamanujanSelberg.Pl K) (y : (Fv K w)ˣ) : locId w y = ofFin (finId w y) := by
  refine Units.ext (Prod.ext ?_ rfl)
  show ((RamanujanSelberg.finitePlaceEmbedding (n := 1) w (RamanujanSelberg.blockScalarDiagonal 1 y)).val.det).1 = 1
  rw [Matrix.det_fin_one]
  show (1 : InfiniteAdeles₂ K) + 0 = 1
  rw [add_zero]

theorem no_small' {z : ℂ} (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1 / 2) : z = 1 := by
  have b : ∀ k : ℕ, 1 / 2 < ‖z‖ ^ k ∧ ‖z‖ ^ k < 2 := fun k => by
    have h1 := abs_norm_sub_norm_le (z ^ k) 1
    rw [norm_pow, norm_one] at h1
    have := abs_le.1 h1
    constructor <;> linarith [h k]
  have hz : ‖z‖ = 1 := by
    rcases lt_trichotomy ‖z‖ 1 with h1 | h1 | h1
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) h1
      linarith [(b n).1]
    · exact h1
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt 2 h1
      linarith [(b n).2]
  exact AdelicSymplecticBasics.no_small hz fun k => (h k).trans (by norm_num)

theorem hc_open (μ : HeckeCharacter₂ K) : IsOpen ((muF μ).ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) := by
  have hcs : CompactSpace (AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K) := isCompact_iff_compactSpace.1 AutomorphicRepresentationsGL.isCompact_UO
  have td : TotallyDisconnectedSpace (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := ⟨fun s _ hs a ha b hb => AutomorphicRepresentationsGL.ext_ev fun v =>
    (hs.image _ (AutomorphicRepresentationsGL.ev_cont v).continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩⟩
  have td' : TotallyDisconnectedSpace (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := ⟨fun s _ hs a ha b hb => Units.ext
    ((hs.image _ Units.continuous_val.continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)⟩
  have c : Continuous fun y : AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K => (μ.χ (ofFin y.1) : ℂ) :=
    Units.continuous_val.comp (μ.cont.comp (ofFin_cont.comp continuous_subtype_val))
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K) (U := {y | ‖(μ.χ (ofFin y.1) : ℂ) - 1‖ < 1 / 2})
    (isOpen_lt (c.sub continuous_const).norm continuous_const) (by
      show ‖(muF μ 1 : ℂ) - 1‖ < 1 / 2
      simp)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset
    ((AutomorphicRepresentationsGL.isOpen_integralFiniteAdeleUnits.isOpenMap_subtype_val _ U.isOpen).mem_nhds ⟨1, one_mem U, rfl⟩) ?_)
  rintro _ ⟨y, hy, rfl⟩
  refine Units.ext (no_small' fun k => ?_)
  have := hU (pow_mem hy k)
  change ‖(muF μ (((y ^ k : AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K)) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : ℂ) - 1‖ < 1 / 2 at this
  simpa using this

end ArtinGaloisProofs.LocalIdeleConjugation
