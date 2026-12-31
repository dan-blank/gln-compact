import ArtinConjecture.AllFields.Lifts.TwistRings.AbstractTwistRing
import ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.GaloisLifts.TwistRingValuations
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing
open Ideal hiding map_mul map_pow
variable {p : ℕ} [Fact p.Prime] {C C' R G : Type} [CommRing C] [CommRing C'] [CommRing R] [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G]
local notation "𝐏" => Iwasawa C G

scoped instance cnl [IsCNL C] [PComplete p C] : IsCNL 𝐏 := {}

variable [PComplete p C]

variable (p C) in
theorem charRes [IsLocalRing C] : CharP (ResidueField C) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast (residue C) p).symm.trans ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p C)))

scoped instance pComplete_residueField [IsLocalRing C] : PComplete p (ResidueField C) := have := charRes p C; inferInstance

omit [Fact p.Prime] in
include hG in
theorem of_small [IsLocalRing C] (g : G) : of C g - 1 ∈ maximalIdeal 𝐏 := fun h => by simpa using h.map (aug C G)

include hG in
theorem congr_of [IsLocalRing R] [IsNoetherianRing R] (hp : (p : R) ∈ maximalIdeal R) (ψ ψ' : 𝐏 →+* R) (J : Ideal R) (sm : ∀ g, ψ (of C g) - 1 ∈ maximalIdeal R)
    (hC : ∀ c, ψ (algebraMap C _ c) - ψ' (algebraMap C _ c) ∈ J) (h : ∀ g, ψ (of C g) - ψ' (of C g) ∈ J) (f) : ψ f - ψ' f ∈ J := by
  simp only [← Ideal.Quotient.eq (I := J)] at *
  nontriviality R ⧸ J
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := J))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := J))
  exact congr($(ringHom_ext' (p := p) (maximalIdeal (R ⧸ J)) (F := (Ideal.Quotient.mk J).comp ψ) (F' := (Ideal.Quotient.mk J).comp ψ')
    (map_nonunit (Ideal.Quotient.mk J) _ hp) (fun g => map_nonunit (Ideal.Quotient.mk J) _ (sm g)) hC h) f)

variable {η : G →ₜ* Multiplicative ℤ_[p]} {γ : G}

theorem congr_dir [IsLocalRing R] [IsNoetherianRing R] (hp : (p : R) ∈ maximalIdeal R) (hγ : η γ = .ofAdd 1) (ψ ψ' : 𝐏 →+* R) (J : Ideal R)
    (sm : ∀ g, ψ (of C g) - 1 ∈ maximalIdeal R) (sm' : ∀ g, ψ' (of C g) - 1 ∈ maximalIdeal R) (hC : ∀ c, ψ (algebraMap C _ c) = ψ' (algebraMap C _ c))
    (h : ∀ g, η g = 1 → ψ (of C g) - ψ' (of C g) ∈ J) (h' : ψ (of C γ) - ψ' (of C γ) ∈ J) (f) : ψ f - ψ' f ∈ J := by
  have su (z : ℤ_[p]) : ∃ g, (η g).toAdd = z := PadicInt.denseRange_natCast.induction_on z
    (isCompact_range (continuous_toAdd.comp η.continuous)).isClosed fun m => ⟨γ ^ m, by simp [hγ]⟩
  refine congr_of hp ψ ψ' J sm (by simp [hC]) (fun g => ?_) f
  rw [← Quotient.eq_zero_iff_mem]
  refine IsHausdorff.haus (I := maximalIdeal R) inferInstance _ fun n => SModEq.zero.2 ?_
  obtain ⟨z, hz⟩ := mem_span_singleton.1 (PadicInt.appr_spec n (η g).toAdd)
  generalize (η g).toAdd.appr n = m at hz
  obtain ⟨a, rfl⟩ := su z
  obtain ⟨k, hk, rfl⟩ : ∃ k, η k = 1 ∧ g = k * γ ^ m * a ^ p ^ n :=
    ⟨g / a ^ p ^ n / γ ^ m, Multiplicative.toAdd.injective (by simp [hγ]; linear_combination hz), by simp⟩
  convert Submodule.smul_mem_smul (n := Ideal.Quotient.mk J (ψ (of C (k * γ ^ m))))
    (sub_mem (pow_pow_sub_one_mem hp (sm a) n) (pow_pow_sub_one_mem hp (sm' a) n)) Submodule.mem_top using 1
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_sub, map_mul, map_pow, Ideal.Quotient.eq.2 h', Ideal.Quotient.eq.2 (h k hk)]
  ring

variable [IsCNL C]

variable (η γ) in
structure IsSub (b : 𝐏) (s : 𝐏 →ₐ[C] 𝐏) : Prop where
  dir : η γ = .ofAdd 1
  small : b - 1 ∈ maximalIdeal 𝐏
  fix : ∀ g, η g = 1 → s (of C g) = of C g
  val : s (of C γ) = b
  dvd : ∀ f, of C γ - b ∣ f - s f

namespace IsSub
variable {b b' : Iwasawa C G} {s s' : Iwasawa C G →ₐ[C] Iwasawa C G} (h : IsSub η γ b s)
include h

theorem mem {I : Ideal 𝐏} (m : of C γ - b ∈ I) {f} : s f ∈ I ↔ f ∈ I := by
  rw [← Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq.2 (I.mem_of_dvd (h.dvd f) m), Quotient.eq_zero_iff_mem]

theorem max {f} : s f ∈ maximalIdeal 𝐏 ↔ f ∈ maximalIdeal 𝐏 := h.mem (mem_eq (sub_mem (of_small γ) h.small) (by ring))

theorem one {f} (m : f - 1 ∈ maximalIdeal 𝐏) : s f - 1 ∈ maximalIdeal 𝐏 := mem_eq (h.max.2 m) (by simp)

theorem map [IsCNL C'] [PComplete p C'] (ι : C →+* C') {s'} (h' : IsSub η γ (mapCoeff G ι b) s') (f) : mapCoeff G ι (s f) = s' (mapCoeff G ι f) := by
  refine sub_eq_zero.1 (congr_dir (PComplete.mem_maximalIdeal p _) h.dir ((mapCoeff G ι).comp s.toRingHom) (s'.toRingHom.comp (mapCoeff G ι)) ⊥ (fun g => ?_)
    (fun g => mem_eq (h'.one (of_small g)) (by simp)) (by simp) (fun g e => by simp [h.fix g e, h'.fix g e]) (by simp [h.val, h'.val]) f)
  have := (h.mem (I := (maximalIdeal _).comap (mapCoeff G ι)) (mem_comap.2 (mem_eq (sub_mem (of_small γ) h'.small) (by simp))) (f := of C g - 1)).2
    (mem_comap.2 (mem_eq (of_small g) (by simp)))
  exact mem_eq (mem_comap.1 this) (by simp)

end IsSub

variable (p) in
structure IsCoord (K : Set G) (β : 𝐏) : Prop where
  mem : β ∈ maximalIdeal 𝐏
  dir : ∃ (η : G →ₜ* Multiplicative ℤ_[p]) (γ : G), η γ = .ofAdd 1 ∧ (∀ k ∈ K, η k = 1) ∧
    ∀ J : Ideal 𝐏, (∀ c ∈ maximalIdeal C, algebraMap C _ c ∈ J) → (∀ g, η g = 1 → of C g - 1 ∈ J) → β ∈ J → of C γ - 1 ∈ J

namespace IsCoord
variable {K : Set G} {β : Iwasawa C G} (h : IsCoord p K β)
include h

theorem map [IsCNL C'] [PComplete p C'] (ι : C →+* C') [IsLocalHom ι] : IsCoord p K (mapCoeff G ι β) := by
  obtain ⟨η, γ, a, b, c⟩ := h.dir
  exact ⟨map_nonunit _ _ h.mem, η, γ, a, b, fun J x y z => by
    simpa using c (J.comap (mapCoeff G ι)) (fun c m => by simpa using x _ (map_nonunit ι c m)) (by simpa using y) z⟩

end IsCoord
end ArtinAllFields.GaloisLifts.TwistRingValuations
