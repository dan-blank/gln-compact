import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Functoriality.SmallRank.RepresentationTheory.BrauerInduction.NilpotentSubgroups
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
section

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

structure Hy (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
    (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (D : Set (Ideal Zb)) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)) : Prop where
  odd : Odd n
  one : 1 < n
  fd : Fd L
  tr : TR Lp
  gal : GalOver (kp L) Lp
  ram : RamSpl L Lp
  rep : IsRep (Gal L) r
  pol : Pol (kp L) L (eps l) (gen r)
  irr : Irr (Gal (Lp ⊔ L)) (gen r)
  unr : UnramifiedAtNonsplitPlaces L l r
  dv : IsSplitPlaceSetAwayFromEll l L D
  two : Two D ∅
  spl : ∀ P ∈ D, loc (kp L) P ≤ Gal Lp
  au : AutOver l n (Lp ⊔ L) ι r D π'

structure Br (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
    (D : Set (Ideal Zb)) where
  pos : 0 < n
  Γ : Type
  [gr : Group Γ]
  [fin : Finite Γ]
  q : Gal L →* Γ
  sur : Function.Surjective q
  ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)
  I : Type
  [ft : Fintype I]
  m : I → ℤ
  H : I → Subgroup Γ
  χ : ∀ i, H i →* ℂˣ
  nil : ∀ i, Group.IsNilpotent (H i)
  bra : ∀ g, ∑ i, (m i : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g = 1
  E : I → Fld
  [nf : ∀ i, NumberField (E i)]
  le : ∀ i, L ≤ E i
  sub : ∀ i (g : Gal L), (g : G) ∈ Gal (E i) ↔ q g ∈ H i
  f : ∀ i, Cusp (E i) (Fin n)
  au : ∀ i, AutOver l n (E i) ι r D (f i)
  c : ∀ i, Gal (E i) →* ℂˣ
  cc : ∀ i (g : Gal (E i)) (g' : Gal L) (x : H i), (g : G) = g' → q g' = x → c i g = χ i x
  η : ∀ i, Hecke (E i)
  art : ∀ i, AutomorphicRepresentationsGL.IsArt (c i) (η i)
  A : I → Isob L
  un : ∀ i, AutomorphicTensorProduct.Unit (A i)
  wai : ∀ i, IsWeakAutomorphicInduction (le i) {cf ((f i).tw (η i)) pos} (A i)
attribute [instance] Br.gr Br.fin Br.ft Br.nf

section
variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}
  {D : Set (Ideal Zb)}
def Br.X (b : Br l n L Lp ι r D) : Isob L := ∑ i, (b.m i).toNat • b.A i
def Br.Y (b : Br l n L Lp ι r D) : Isob L := ∑ i, (-b.m i).toNat • b.A i
def Br.ip (b : Br l n L Lp ι r D) (i j : b.I) : ℂ :=
  (Nat.card b.Γ : ℂ)⁻¹ * ∑ᶠ γ : b.Γ, SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹
end

end DworkFamily.BrauerGaloisStep
end
end
section

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.BrauerSubgroupMaps
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def cH (η : Hecke K) : GA K (Fin n) →* ℂˣ where
  toFun g := η.χ (adelicDet g)
  map_one' := by
    have : adelicDet (1 : GA K (Fin n)) = 1 := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · funext w; exact map_one _
      · funext w; exact map_one _
      · exact map_one _
    rw [this, map_one]
  map_mul' a b := by
    have : adelicDet (a * b) = adelicDet a * adelicDet b := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · funext w; exact map_mul _ _ _
      · funext w; exact map_mul _ _ _
      · exact map_mul _ _ _
    rw [this, map_mul]

theorem maps_mul {j : GL (Fin n) ℂ →* GA K (Fin n)} {P : Submodule ℂ (GL (Fin n) ℂ → ℂ)}
    {V : Submodule ℂ (GA K (Fin n) → ℂ)} {c : GA K (Fin n) →* ℂˣ} (hc : ∀ g, c (j g) = 1)
    (h : Maps j P V) : Maps j P (V.map (mulFn fun g => (c g : ℂ))) := by
  obtain ⟨T, hT, f, hf, ne⟩ := h
  refine ⟨(mulFn fun g => (c g : ℂ)) ∘ₗ T, fun f hf => ?_, f, hf, ?_⟩
  · obtain ⟨a, b, d⟩ := hT f hf
    refine ⟨Submodule.mem_map_of_mem a, fun k hk => ?_, fun X g => ?_⟩
    · funext x
      show (c x : ℂ) * T (SymplecticTransfer.rt k f) x = (c (x * j k) : ℂ) * T f (x * j k)
      rw [b k hk, map_mul, hc, mul_one]; rfl
    · have e : (fun t : ℝ => ((mulFn fun g => (c g : ℂ)) ∘ₗ T) f (g * j (matrixExpGL X t))) =
          fun t : ℝ => (c g : ℂ) * T f (g * j (matrixExpGL X t)) := by
        funext t
        show (c (g * j (matrixExpGL X t)) : ℂ) * _ = _
        rw [map_mul, hc, mul_one]
      rw [e]
      exact (d X g).const_mul _
  · intro e
    refine ne (funext fun x => ?_)
    have := congrFun e x
    exact (mul_eq_zero.1 this).resolve_left (Units.ne_zero _)

theorem map_map_inv (V : Submodule ℂ (GA K (Fin n) → ℂ)) (c : GA K (Fin n) →* ℂˣ) :
    (V.map (mulFn fun g => (c g : ℂ))).map (mulFn fun g => ((c⁻¹) g : ℂ)) = V := by
  rw [← Submodule.map_comp]
  have : (mulFn fun g => ((c⁻¹) g : ℂ)) ∘ₗ (mulFn fun g => (c g : ℂ)) = LinearMap.id := by
    ext f x
    show ((c⁻¹) x : ℂ) * ((c x : ℂ) * _) = _
    rw [← mul_assoc, ← Units.val_mul, MonoidHom.inv_apply, inv_mul_cancel]; simp
  rw [this, Submodule.map_id]

theorem maps_iff {j : GL (Fin n) ℂ →* GA K (Fin n)} {P : Submodule ℂ (GL (Fin n) ℂ → ℂ)}
    {V : Submodule ℂ (GA K (Fin n) → ℂ)} {c : GA K (Fin n) →* ℂˣ} (hc : ∀ g, c (j g) = 1) :
    Maps j P (V.map (mulFn fun g => (c g : ℂ))) ↔ Maps j P V :=
  ⟨fun h => by
    have := maps_mul (c := c⁻¹) (fun g => by rw [MonoidHom.inv_apply, hc, inv_one]) h
    rwa [map_map_inv] at this, maps_mul hc⟩

theorem orElse_cases {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (π : Cusp K ι)
    (V : Submodule ℂ (GA K ι → ℂ)) : π.orElse V = π ∨ (π.orElse V).1 = V := by
  by_cases h : IsCusp V
  · exact Or.inr (congrArg Subtype.val (dif_pos h))
  · exact Or.inl (dif_neg h)

theorem tw_cases (π : Cusp K (Fin n)) (η : Hecke K) :
    π.tw η = π ∨ (π.tw η).1 = π.1.map (mulFn fun g => (cH (n := n) η g : ℂ)) :=
  orElse_cases π _

theorem parC_tw (π : Cusp K (Fin n)) (η : Hecke K) (h : ∀ w g, cH (n := n) η (jC w g) = 1) (w : CP K) :
    (π.tw η).parC w = π.parC w := by
  rcases tw_cases π η with e | e
  · rw [e]
  · unfold Cusp.parC
    congr 1
    funext φ
    refine propext ?_
    unfold HasComplexParameter
    rw [e]
    exact exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => maps_iff (h w)

theorem inf_tw [IsTotallyComplex K] (π : Cusp K (Fin n)) (η : Hecke K) (h : ∀ w g, cH (n := n) η (jC w g) = 1)
    (τ : K →+* ℂ) : (π.tw η).inf τ = π.inf τ := by
  have hr : ¬ (InfinitePlace.mk τ).IsReal :=
    InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  simp only [Cusp.inf, dif_neg hr, parC_tw π η h]

end DworkFamily.BrauerSubgroupMaps
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace DworkFamily.WeilCharacterSupport
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open Matrix
variable {l n : ℕ} [Fact l.Prime]
theorem roots_pow (A : Mat n ℂ) (k : ℕ) : (A ^ k).charpoly.roots = A.charpoly.roots.map (· ^ k) := by
  rw [GaloisRepresentationBasics.charpoly_pow₂ (charpoly_eq_polyOf_roots A) k, GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C]
end DworkFamily.WeilCharacterSupport
end
end
