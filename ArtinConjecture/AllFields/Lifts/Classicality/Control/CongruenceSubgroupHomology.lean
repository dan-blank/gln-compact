import ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.NeatLatticeStabilisers
noncomputable section
open scoped Classical
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.CongruenceSubgroupHomology
open CategoryTheory ArtinSoluble.L.Op.FiniteDomination
open ArtinSoluble.Z.K (cob map_cob cob_congr cob_map cob_ofFn)
open groupHomology.inhomogeneousChains (d d_single)
variable {O G : Type} [CommRing O] [Group G] (W : Rep.{0} O G) {n : ℕ}

variable [IsNoetherianRing O]

open Cx Cx.Lc NumberField
open _root_.ArtinAllFields.Ch (GeneralLinearOver)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {U : Subgroup (GA K N)} (o : IsOpen (U : Set (GA K N)))
include o

theorem exists_dom : ∃ V ≤ U, IsOpen (V : Set (GA K N)) ∧
    letI : MulAction (GeneralLinearOver K N) (GA K N ⧸ V) := .compHom _ rat; Nonempty (Dominated (GeneralLinearOver K N) (GA K N ⧸ V)) := by
  have ne : (wild 3 K).Nonempty := by
    obtain ⟨P, h, m⟩ := exists_max_ideal_of_mem_nonunits (a := ((3 : ℕ) : 𝓞 K)) fun u => by
      rw [← map_natCast (algebraMap ℤ (𝓞 K)), isUnit_map_iff, Int.isUnit_iff] at u; omega
    exact ⟨⟨P, h.isPrime, fun e => by simp [e] at m⟩, m⟩
  let V := U ⊓ cong 3 K N
  have o : IsOpen (V : Set (GA K N)) := o.inter isOpen_cong
  let _ : MulAction (GeneralLinearOver K N) (GA K N ⧸ V) := .compHom _ rat
  refine ⟨V, inf_le_left, o, adelic (U := V) (isCompact_cong.of_isClosed_subset (V.isClosed_of_isOpen o) fun _ => And.right) o (fun _ _ => rfl) fun γ b m f => ?_⟩
  obtain ⟨n, n0, e⟩ := f.exists_pow_eq_one
  exact Units.ext (Matrix.ext_iff_mulVec.2 fun x => by simpa using EpsilonCharacter.mulVec_eq_self_of_pow_mulVec_eq_self ne (by decide) (x := x) m.2 n0.ne' (by simp [e]))

theorem classes : ∃ F : Finset (GA K N), ∀ g, ∃ γ : GeneralLinearOver K N, ∃ f ∈ F, ∃ j ∈ U, g = rat γ * f * j := by
  obtain ⟨V, le, -, ⟨D⟩⟩ := exists_dom o
  let _ : MulAction (GeneralLinearOver K N) (GA K N ⧸ V) := .compHom _ rat
  refine ⟨D.fin.toFinset.image (·.2.out), fun a => ?_⟩
  obtain ⟨⟨γ, h⟩, -⟩ := (Finsupp.mem_supported ℤ _).1 (D.mem a []) (show [] ∈ _ by simp [D.nil, dl])
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul V (rat γ * a)
  exact ⟨γ⁻¹, _, Finset.mem_image.2 ⟨_, D.fin.mem_toFinset.2 h, e⟩, _, le (inv_mem u.2), by rw [map_inv]; group⟩

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.CongruenceSubgroupHomology
