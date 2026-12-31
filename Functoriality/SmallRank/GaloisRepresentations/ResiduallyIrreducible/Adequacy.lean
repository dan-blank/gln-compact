import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Functoriality.SmallRank.GaloisRepresentations.Adequacy.CocyclesModuloScalars
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SubgroupsNormalizedBySL2
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.AuxiliaryPlaces
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistedMonodromy
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.FibreDeterminant
import Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TwoCharacterSums
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.SolubleField
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.EllipticCurves.GaloisImage.FrobeniusSquareRoots
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightLemmas
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.DihedralCase
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.AutomorphicDatum
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CharacteristicZeroLift
import Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.IntegralHeckeEigenvalues
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.SubgroupsGL2
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalKummerTheory
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
open DworkFamily (K0)
open DworkFamily.M (HasFrobeniusFixedEntries)
open TotallyRealModularity.D.p (K0_le normal_K0 cyc_ab exists_rational_over_finite_field tr_F1)
open TotallyRealModularity.D.q
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.Rb
variable {l N : ℕ} [Fact l.Prime]

theorem tw_val (r : Rep 2 (kl l)) (θ : G → (kl l)ˣ) (g : G) : (TensorProductLifting.tw r θ g).val = (θ g : kl l) • (r g).val := by
  simp only [TensorProductLifting.tw, TensorProductLifting.dg, Units.val_mul]
  rw [Matrix.smul_eq_diagonal_mul]

end TotallyRealModularity.Rb
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf)
noncomputable section
namespace TotallyRealModularity.PlaceOrbitRepresentatives₂.A

theorem off_smul {B : Finset ℕ} {P : Ideal Zb} (h : Off B P) (g : G) : Off B (g • P) := fun p hp pp m =>
  h p hp pp (by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at m
    have e : g⁻¹ • (p : Zb) = p := Subtype.ext (by
      show (g⁻¹ : G) ((p : Zb) : Qb) = ((p : Zb) : Qb)
      simp)
    rwa [e] at m)

theorem near {O : ValuationSubring Qb} {a τ : Qb} {N : ℕ} (h : O.valuation (a - τ) < 1) (t1 : O.valuation τ ≤ 1)
    (t2 : O.valuation (τ ^ N - 1) = 1) : O.valuation a ≤ 1 ∧ O.valuation (a ^ N - 1) = 1 := by
  have a1 : O.valuation a ≤ 1 := by
    have := O.valuation.map_add (a - τ) τ
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le t1)
  refine ⟨a1, ?_⟩
  have s1 : O.valuation (∑ i ∈ Finset.range N, a ^ i * τ ^ (N - 1 - i)) ≤ 1 :=
    O.valuation.map_sum_le fun i _ => by
      rw [map_mul, map_pow, map_pow]; exact mul_le_one' (pow_le_one' a1 _) (pow_le_one' t1 _)
  have lt : O.valuation (a ^ N - τ ^ N) < 1 := by
    rw [← geom_sum₂_mul, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right s1 zero_le h
  have : a ^ N - 1 = (a ^ N - τ ^ N) + (τ ^ N - 1) := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (lt.trans_eq t2.symm), t2]

def rootSetSubMulAction (f : ℚ[X]) : SubMulAction G Qb where
  carrier := f.rootSet Qb
  smul_mem' g z hz := by
    rw [Polynomial.mem_rootSet] at hz ⊢
    exact ⟨hz.1, by rw [AlgEquiv.smul_def, ← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply, hz.2, map_zero]⟩

instance (f : ℚ[X]) : Finite (rootSetSubMulAction f) := (Polynomial.rootSet_finite f Qb).to_subtype

end TotallyRealModularity.PlaceOrbitRepresentatives₂.A
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (K0 Jac ActsOnRootsOfUnityByPow)
open DworkFamily.M (HasFrobeniusFixedEntries)
set_option linter.unusedSectionVars false
noncomputable section
open TotallyRealModularity.D TotallyRealModularity.D.p
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem off_smul)
open TotallyRealModularity.SolubleFieldChebotarev (max_smul)
namespace TotallyRealModularity.ResidualIrreducibilityPlaces

theorem finPlaces {F V : Fld} {Q : Ideal Zb → Prop} (fin : Finite (G ⧸ Gal V))
    (h : ∀ g ∈ Gal F, ∃ P, Q P ∧ P.IsMaximal ∧ ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal V) :
    ∃ B₁ : Finset ℕ, ∀ g ∈ Gal F, ∃ P, (Q P ∧ ¬ Off B₁ P) ∧ ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal V := by
  let I := {q : G ⧸ Gal V // ∃ g ∈ Gal F, (g : G ⧸ Gal V) = q}
  have ex : ∀ q : I, ∃ P, Q P ∧ P.IsMaximal ∧ ∃ φ ∈ Dec P, (φ : G ⧸ Gal V) = q.1 := fun ⟨_, g, a, e⟩ => by
    obtain ⟨P, c, m, φ, d, n⟩ := h g a
    exact ⟨P, c, m, φ, d, (QuotientGroup.eq.2 n).trans e⟩
  choose f hQ hm hf using ex
  have ex₂ : ∀ q : I, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ f q := fun q => by
    have := hm q
    exact exists_prime_under (f q)
  choose p hp hP using ex₂
  have := Fintype.ofFinite I
  refine ⟨Finset.univ.image p, fun g a => ?_⟩
  obtain ⟨φ, d, e⟩ := hf ⟨g, g, a, rfl⟩
  exact ⟨_, ⟨hQ _, fun o => o _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hp _) (hP _)⟩, φ, d, QuotientGroup.eq.1 e⟩

theorem irr_of {k : Type} [Field k] {B L V : Fld} {N : ℕ} {ρ : Rep 2 k} {H : Subgroup G} (hH : H ≤ Gal (B ⊔ cyc N))
    (hb : Irr H ρ) (dj : LinearlyDisjointFromGalois B L V) (BL : B ≤ L) (BV : B ≤ V) (CV : cyc N ≤ V) (hr : IsHom (Gal B) ρ)
    (kV : ∀ g ∈ Gal V, ρ g = 1) : Irr (Gal (L ⊔ cyc N)) ρ := fun W hW => hb W fun g hg v hv => by
  obtain ⟨g1, g2⟩ := mem_Gal_sup.1 (hH hg)
  obtain ⟨h, hL, m⟩ := dj g g1
  have e := hr h (Gal_anti BL hL) _ (Gal_anti BV m)
  rw [mul_inv_cancel_left, kV _ m, mul_one] at e
  have c : h ∈ Gal (cyc N) := by simpa using mul_mem g2 (inv_mem (Gal_anti CV m))
  rw [e]
  exact hW h (mem_Gal_sup.2 ⟨hL, c⟩) v hv
end TotallyRealModularity.ResidualIrreducibilityPlaces
namespace TotallyRealModularity
theorem potAutomorphyDisjointImplication_holds : ResiduallyIrreducible.PotAutomorphyDisjointImplication := by
  intro fam mon dv cur wt seed swp ⟨C, lft⟩ p _ F X ιp ρb N f hp bs fX gX
  have pp : p.Prime := Fact.out
  have p2 : p ≠ 2 := by omega
  have tF := bs.tr
  have fF := tF.1
  have nF : NumberField F := nf F
  have pr := bs.par
  have pN := bs.ndvd
  have ord := bs.ord
  have KE := bs.le
  have N7 := pr.2
  have N0 : 0 < N := by omega
  obtain ⟨c₀, φ₀, hφ₀⟩ : ∃ c, IsComplexConjugation₄ c := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have hc₀ : IsComplexConjugation₄ c₀ := ⟨φ₀, hφ₀⟩
  have cF : c₀ ∈ Gal F := PolarisedDeformation.hf.tr_conj tF hc₀
  obtain ⟨Jp, hJp⟩ := fam p (DworkFamily.jOf ιp φ₀)
  obtain ⟨Fp⟩ := hJp N 2 (N - 1) pr.1 pN
  obtain ⟨Yp, mp⟩ := mon N p f _ Jp Fp pr pN hp ord
  have gFF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  have z1 : (0 : Qb) ^ N ≠ 1 := by rw [zero_pow N0.ne']; exact zero_ne_one
  have z0 := hom_red (dv N p _ _ Jp Fp Yp F 0 pr p2 mp tF KE (zero_mem _) z1 pN).1
  obtain ⟨T, sT, MT, kT⟩ := exSol (F := F) (M := F ⊔ cyc N) (r := red (WeightZeroOneTwistedFibre Fp 0)) (fd_sup tF.1 (fd_cyc N0))
    (Pg.go_sup gFF fun g _ => PolarisedDeformation.hf.normal_cyclotomicField N g)
    (fun a ha b hb => mem_Gal_sup.2 ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), cyc_ab N0 a b⟩)
    (fz_mono z0 (Gal_anti le_sup_left)) fun a ha b hb => by
      simp only [red, ← map_mul, weightZeroOneTwistedFibre_zero_comm Fp (by omega) tF KE a ha b hb]
  have FT : F ≤ T := le_sup_left.trans MT
  have CT : cyc N ≤ T := le_sup_right.trans MT
  obtain ⟨hr, Nr, fNr, kr⟩ := id bs.fz
  obtain ⟨V, fV, le, nV, -⟩ := exists_normal' (fd_sup fX (fd_sup sT.2.1 fNr))
  have XV : X ≤ V := le_sup_left.trans le
  have TV : T ≤ V := (le_sup_left.trans le_sup_right).trans le
  have FV := FT.trans TV
  have CV := CT.trans TV
  have kV : ∀ g ∈ Gal V, ρb g = 1 := fun g hg =>
    kr g ⟨Gal_anti FV hg, Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg⟩
  obtain ⟨l, lp, hl, sl, l1⟩ := exL chebotarevDegreeOne_holds fV nV N0 CV ((p ^ f) ^ 2 + (4 * N + 7) + C + 24)
  have := Fact.mk lp
  have lN : ¬ l ∣ N := fun d => by have := Nat.le_of_dvd N0 d; omega
  have l2 : l ≠ 2 := by omega
  obtain ⟨ιl⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨Jl, hJl⟩ := fam l (DworkFamily.jOf ιl φ₀)
  obtain ⟨Fl⟩ := hJl N 2 (N - 1) pr.1 lN
  obtain ⟨Yl, ml⟩ := mon N l 1 _ Jl Fl pr lN (by omega) (ord_one (by omega) l1)
  rw [pow_one] at ml
  obtain ⟨Z, hZ⟩ := bs.rat
  obtain ⟨F', a, gF', tF', aF, aN, ip, il, hl', hP'⟩ := cur N p (p ^ f) l _ _ Jp Jl Fp Fl Yp Yl F V ρb Z
    (insert l (Finset.range (N + 1))) pr p2 pN lN ⟨f, ord.2.1, rfl⟩ (by omega) mp ml tF KE bs.fz hZ fV (nV.over FV)
    fun P m h σ hσ => ⟨kV σ (sl P m h hσ.1), kT σ (Gal_anti TV (sl P m h hσ.1))⟩
  obtain ⟨K', gK', lK', tK', -, dK'⟩ := SolubleFieldChebotarev.core (l := l) gF'.1 tF'
  have fin : Finite (G ⧸ Gal V) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal V)
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal Zb → Prop, ∀ P, Q P ↔ P.IsMaximal ∧ Off (insert l (Finset.range (N + 1))) P ∧
    ∀ s ∈ Gal F, Dec (s • P) ≤ Gal F' ∧ Unram F' (s • P) (WeightZeroOneTwistedFibre Fl a) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨B₁, cS⟩ := ResidualIrreducibilityPlaces.finPlaces (F := F) (V := V) (Q := Q) fin fun g hg => by
    obtain ⟨P, φ, m, o, fr, e, d⟩ := hP' g hg
    exact ⟨P, (hQ P).2 ⟨m, o, d⟩, m, φ, frob_Dec fr, e⟩
  obtain ⟨S, hS⟩ : ∃ S : Set (Ideal Zb), ∀ P, P ∈ S ↔ Q P ∧ ¬ Off B₁ P := ⟨Set.ofPred _, fun _ => Iff.rfl⟩
  simp only [← hS] at cS
  have sS : ∀ P ∈ S, ∀ g ∈ Gal F, g • P ∈ S := fun P h g hg => by
    obtain ⟨q, o⟩ := (hS P).1 h
    obtain ⟨m, o1, d⟩ := (hQ P).1 q
    exact (hS _).2 ⟨(hQ _).2 ⟨max_smul m g, (off_smul g).2 o1, fun s hs => by
      rw [← mul_smul]; exact d _ (mul_mem hs hg)⟩, by rw [off_smul]; exact o⟩
  have dS : ∀ P ∈ S, Dec P ≤ Gal K' := fun P h => dK' P fun x hx => (((hQ P).1 ((hS P).1 h).1).2.2 x hx).1
  have spl : SplC l K' := fun P m h => dK' P fun x hx y hy =>
    (hl' (x • P) (max_smul m x) ((nat_smul_mem _ _).2 h)).1
      ⟨hy, Gal_anti FV (sl _ (max_smul m x) ((nat_smul_mem _ _).2 h) hy)⟩
  have nK' : NumberField K' := { to_finiteDimensional := tK'.1 }
  have KK : K0 N 2 (N - 1) ≤ K' := KE.trans (gF'.1.trans lK')
  obtain ⟨r0, -, d0, -⟩ := dv N l l _ Jl Fl Yl K' 0 pr l2 ml tK' KK (zero_mem _) z1 lN
  obtain ⟨ra, ua, da, -⟩ := dv N l l _ Jl Fl Yl K' a pr l2 ml tK' KK (lK' aF) aN lN
  obtain ⟨s1, s2⟩ := seed N l _ Jl Fl ιl pr l1 (by omega)
  obtain ⟨π₀, w₀, sp₀, fr₀⟩ := s1 K' tK' KK spl d0
  have il' := il.mono (Gal_anti lK')
  obtain ⟨K, E₀, nK, π, gK, lK, tK, iq, dL, w, at'⟩ := lft l F K' ιl π₀ (WeightZeroOneTwistedFibre Fl 0) (WeightZeroOneTwistedFibre Fl a) S B₁ (by omega) gK' tK'
    (Pg.unramIn_of_SplC spl) w₀
    (fun P m h => ⟨sp₀ P m fun b => lN (dvd_of m lp h b), wt N l _ Jl Fl K' P a pr l1 (by omega) tK'.1 KK m h
      (spl P m h) (lK' aF) (hl' P m h).2 (il'.mono inf_le_right)⟩) r0 ra fr₀ ua da il'
    (fun P h => by
      obtain ⟨q, o⟩ := (hS P).1 h
      obtain ⟨m, x, d⟩ := (hQ P).1 q
      obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp x
      have u := (d 1 (one_mem _)).2
      rw [one_smul] at u
      exact ⟨m, o1, o, dS P h, sp₀ P m (natCast_notMem_of_off_range m N0 o2), fun g hg => u g ⟨hg.1, Gal_anti lK' hg.2⟩, sS P h⟩)
    fun L fL le uL dL => s2 L fL (KK.trans le) uL (by
      obtain ⟨P, h, φ, d, m⟩ := cS c₀ cF
      exact ⟨φ, dL P h d, fun e => cc_out (N := N) (by omega) hc₀
        (by simpa using mul_mem e (Gal_anti CV m))⟩)
  have fL : FiniteDimensional ℚ ↥(K ⊔ E₀) := fd_sup tK.1 iq.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fL }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK iq).2
  have dj : LinearlyDisjointFromGalois F (K ⊔ E₀) V := fun g hg => by
    obtain ⟨P, hP, φ, d, m⟩ := cS g hg
    exact ⟨φ, dL P hP d, m⟩
  have irr : Irr (Gal (K ⊔ E₀ ⊔ cyc N)) ρb :=
    ResidualIrreducibilityPlaces.irr_of inf_le_left bs.irr dj (gK.1.trans le_sup_left) FV CV hr kV
  have FK : F' ≤ K := lK'.trans lK
  exact ⟨K, E₀, _, nL, cL, rfl, gK, tK, iq, fun g hg => (dj g hg).imp fun _ h => ⟨h.1, Gal_anti XV h.2⟩,
    swp N p l _ _ Jp Jl Fp Fl ιp ιl K E₀ _ π a ρb pr p2 pN lN (fun x => by simp [DworkFamily.jOf]) rfl tK iq (KK.trans lK) (FK aF) aN
      w at' (ip.mono (Gal_anti FK)) irr⟩
end TotallyRealModularity
end
end
