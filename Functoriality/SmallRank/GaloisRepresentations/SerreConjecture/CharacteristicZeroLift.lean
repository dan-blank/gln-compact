import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.GlobalRingFibre
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.UnramifiedTwist
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineComponents
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureLargePrimes
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Finiteness
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ExtensionClassTransfer
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.SubgroupsGL2
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeight
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TraceZeroMatrices
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalKummerTheory
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.HyperplanePencilLattice
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Module
open PolarisedDeformation (One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim lam loI IsCop Ad integralCyclotomicChar)
open TotallyRealModularity.Kw (cst_ex tr_eq span_lift map_mul_eq_mul_map_of_mem_span map_cst scal isLift_conj_of_residually_one)
open TotallyRealModularity.Q
noncomputable section
namespace TotallyRealModularity.H.o
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {w : G → (Ol l)ˣ}

theorem eQ_alg {g : G} (h : ((w g : Ol l) : Ql l) ∈ E) : eQ w g = algebraMap (OE E) (Ql l) (eO w E g) := by
  show _ = ((integralCyclotomicChar E g * wE w E g : OE E) : Ql l)
  show _ = ((integralCyclotomicChar E g : OE E) : Ql l) * ((wE w E g : OE E) : Ql l)
  rw [coe_coeffCharacter h]; rfl
theorem fib {C A : CompleteNoetherianLocalAlgebra E} [IsDomain A.R] {r : Rep 2 C.R} {γ : T → GL (Fin 2) C.R}
    (hFr : IsFr w F T ρb C r γ) (hI : Irr (Gal F) ρb) (fd : FiniteDimensional ℚ_[l] E)
    (hA : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A.R o = 0)
    {N₀ N₁ : Matrix (Fin 2) (Fin 2) C.R}
    (hN₀ : N₀ ∈ Submodule.span (OE E) {X | ∃ g ∈ Gal F, X = (r g).val})
    (hN₁ : N₁ ∈ Submodule.span (OE E) {X | ∃ g ∈ Gal F, X = (r g).val})
    (h₀ : ∀ i j, (N₀ - (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) C.R)) i j ∈ maximalIdeal C.R)
    (h₁ : ∀ i j, (N₁ - (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) C.R)) i j ∈ maximalIdeal C.R)
    (ψ : C.R →ₐ[OE E] A.R) (hint : ∀ g ∈ Gal F, IsIntegral (OE E) (ψ (r g).val.trace))
    (e0 : ψ (N₀ 0 1) = 0) (e1 : ψ (N₀ 1 0) = 0) (e2 : ψ (N₁ 0 1) = 1)
    (eγ : ∀ P i j, ψ (((γ P).val - 1) i j) = 0) : ∀ m ∈ maximalIdeal C.R, ψ m = 0 := by
  obtain ⟨κ, hκ⟩ := cst_ex C A hA
  have gκ := globalLift_push_fixedDet (A := A) hFr.1 κ
  obtain ⟨β, hβ, hc⟩ := (PolarisedDeformation.D.schur l 2 E (Gal F) ρb A (push (κ : C.R →+* A.R) r) fd two_pos hI gκ.lift).2.2
    _ (globalLift_push_fixedDet (A := A) hFr.1 ψ).lift fun g hg => by
      rw [PolarisedDeformation.df4.tr_push, PolarisedDeformation.df4.tr_push]
      exact tr_eq hA ψ κ hκ _ (hint g hg)
  have c0 := map_mul_eq_mul_map_of_mem_span ψ κ β hc hN₀
  have c1 := map_mul_eq_mul_map_of_mem_span ψ κ β hc hN₁
  rw [map_cst κ hκ h₀] at c0
  rw [map_cst κ hκ h₁] at c1
  have m0 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) C.R).map κ = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have m1 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) C.R).map κ = !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [m0] at c0
  rw [m1] at c1
  have ne : ∀ i, β.val i i ≠ 0 := fun i h => by
    have := hβ i i
    rw [Matrix.sub_apply, h, Matrix.one_apply_eq, zero_sub, neg_mem_iff] at this
    exact this isUnit_one
  obtain ⟨b01, b10, bd⟩ := scal (ne 0) (ne 1) (X := N₀.map ψ) (Y := N₁.map ψ) e0 e1 e2 c0 c1
  have hcm : ∀ s : GL (Fin 2) A.R, cj β (fun _ => s) 1 = s := fun s => by
    have hb : β.val = Matrix.scalar _ (β.val 0 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [b01, b10, bd]
    have : β * s = s * β := Units.ext (by
      rw [Units.val_mul, Units.val_mul, hb]
      exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _))
    simp [cj, this]
  have hr : ∀ g ∈ Gal F, push (ψ : C.R →+* A.R) r g = push (κ : C.R →+* A.R) r g := fun g hg => by
    rw [hc g hg]; exact hcm _
  have hγ : ∀ P, Matrix.GeneralLinearGroup.map (ψ : C.R →+* A.R) (γ P) =
      Matrix.GeneralLinearGroup.map (κ : C.R →+* A.R) (γ P) := fun P => by
    ext i j
    have h1 := eγ P i j
    have h2 := hκ _ (hFr.2.1 P i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h1 h2
    change ψ _ = κ _
    rw [h1, h2]
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  have := (hFr.2.2 A _ _ gκ (fun P => PolarisedDeformation.df4.one_map κ (hFr.2.1 P))).unique
    (y₁ := ψ) (y₂ := κ) ⟨hr, hγ⟩ ⟨fun _ _ => rfl, fun _ => rfl⟩
  intro m hm
  rw [this]; exact hκ m hm


theorem pt_out {C : CompleteNoetherianLocalAlgebra E} {r : Rep 2 C.R} {γ : T → GL (Fin 2) C.R} {Rv : T → CompleteNoetherianLocalAlgebra E}
    {ρv : ∀ P, Rep 2 (Rv P).R} {f : ∀ P, (Rv P).R →ₐ[OE E] C.R} {Z : ∀ P, Set (Pt (Rv P))}
    (fd : FiniteDimensional ℚ_[l] E) (hE : InE w E (Gal F)) (hG : IsFixedDetGlobalLift w F T ρb C r) (hC : Cls F ρv r γ f) (yC : Pt C)
    (hv : ∀ P, ∀ z ∈ van _ (Z P), yC (f P z) = 0) :
    ∃ σ ∈ Lifts (Gal F) ρb, (∀ g ∈ Gal F, eQ w g * (gen σ g).val.det = 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P σ) ∧ ∀ P : T,
        ∃ (γ : GL (Fin 2) (Ol l)) (y : Pt (Rv P)), y ∈ V _ (van _ (Z P)) ∧
          IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) (cj γ σ) := by
  obtain ⟨-, -, h3⟩ := ptInt l E C yC fd
  obtain ⟨⟨σ, hσ⟩, h4⟩ := h3 2 (Gal F) ρb r hG.lift
  have hσ2 := h4 σ hσ
  let yO : C.R →+* Ol l := (yC : C.R →+* Ql l).codRestrict (Ol l) fun c => mem_padicClosureIntegers_iff_norm_le_one₂.2 (pt_le C yC c)
  refine ⟨σ, hσ2, fun g hg => ?_, fun P hP hO g hg => ?_, fun P =>
    ⟨PolarisedDeformation.df4.gm yO (γ P), yC.comp (f P), fun z hz => ?_, fun g hg => ?_⟩⟩
  · have h1 := congrArg yC (hG.det g hg)
    rw [map_mul, AlgHom.commutes, map_one] at h1
    rw [← hσ g hg, show (push (yC : C.R →+* Ql l) r g).val.det = yC (r g).val.det from
      (RingHom.map_det (yC : C.R →+* Ql l) _).symm]
    rw [eQ_alg (E := E) (hE g hg)]
    exact h1
  · have h1 := hσ g hg.2
    rw [push, hG.unr P hP hO g hg, map_one] at h1
    ext i j
    have h2 := congrArg (fun u : GL (Fin 2) (Ql l) => u.val i j) h1
    have h3 : (((σ g).val i j : Ol l) : Ql l) = (1 : Matrix (Fin 2) (Fin 2) (Ql l)) i j := by
      simpa [gen] using h2.symm
    rw [h3]
    by_cases e : i = j <;> simp [e, Matrix.one_apply]
  · rw [RingHom.mem_ker, AlgHom.comp_apply]; exact hv P z hz
  · change PolarisedDeformation.df4.gm (yC : C.R →+* Ql l) (push (f P : (Rv P).R →+* C.R) (ρv P) g) = _
    rw [hC P g hg]
    simp only [cj, gen, map_mul, map_inv]
    rw [show (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) (σ g) =
      push (yC : C.R →+* Ql l) r g from (hσ g hg.2).symm]
    rfl

theorem main : TotallyRealModularity.Q.KhareWintenbergerFixedDetReduction := by
  intro hGl hAd hPr hCn hOb l _ w E F T ρb hR Rv ρv Z e hL hZ hsum hint
  obtain ⟨C, r, γ, hFr⟩ := hGl l w E F T ρb hR
  obtain ⟨D, a, a', B, hIA, hSet, hrk, hH0, hfr⟩ := hAd l w E F T ρb hR
  have hGL := hFr.1
  have hirr : Irr (Gal F) ρb := fun V hV => hR.irr V fun h hh v hv => hV h hh.1 v hv
  have hlift : ∀ P : T, IsLift E (loc F P.1) ρb (maximalIdeal C.R) (cj (γ P) r) := fun P =>
    isLift_conj_of_residually_one (PolarisedDeformation.df4.lift_mono hGL.lift inf_le_right) (hFr.2.1 P)
  choose f hf _ using fun P : T => (hL P).2 C (cj (γ P) r) (hlift P)
  have hCls : Cls F ρv r γ f := fun P g hg => hf P g hg
  obtain ⟨g, R, f', x, π, hcop, hπ, hπf, hk2, hmx⟩ := hPr l E T Rv C f hR.fd
  have hcn := hCn l w E F T ρb hR D a Rv ρv C r γ f g (fun i => π (x i)) hIA hL hFr hCls hmx
  obtain ⟨n, b, hker, hn⟩ := hOb l w E F T ρb hR D a a' B Rv ρv C r γ f g R f' x π hIA hSet hrk hH0
    hfr hL hFr hCls hcop hπ hπf hk2
  set Zs : Set (Pt R) := {z | ∀ P, z.comp (f' P) ∈ Z P}
  have hkd := (PolarisedDeformation.C.copIrr l E T Rv g R f' x Z hR.fd hcop fun P => (hZ P).1).2 e fun P => (hZ P).2.1
  have hsp := (PolarisedDeformation.D.schur l 2 E (Gal F) ρb C r hR.fd two_pos hirr hGL.lift).2.1
  obtain ⟨N₀, hN₀, h₀⟩ := span_lift (E := E) r hsp !![1, 0; 0, 0]
  obtain ⟨N₁, hN₁, h₁⟩ := span_lift (E := E) r hsp !![0, 1; 0, 0]
  let c : Fin 3 ⊕ (T × Fin 2 × Fin 2) → C.R :=
    Sum.elim ![N₀ 0 1, N₀ 1 0, N₁ 0 1 - 1] fun p => ((γ p.1).val - 1) p.2.1 p.2.2
  have hcm : ∀ i, c i ∈ maximalIdeal C.R := fun i => by
    rcases i with i | p
    · fin_cases i
      · simpa [c] using h₀ 0 1
      · simpa [c] using h₀ 1 0
      · simpa [c] using h₁ 0 1
    · exact hFr.2.1 p.1 p.2.1 p.2.2
  let eq := Fintype.equivFin (Fin 3 ⊕ (T × Fin 2 × Fin 2))
  have hm : Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2)) = 3 + 4 * T.card := by
    simp [Fintype.card_sum, Fintype.card_prod]; ring
  choose X' hX' using fun i => hπ (c i)
  let a₂ : Fin (n + Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2))) → R.R := Fin.append b (X' ∘ eq.symm)
  have hbk : ∀ i, b i ∈ RingHom.ker π := fun i => hker ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  have ha₂ : ∀ i, a₂ i ∈ maximalIdeal R.R := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [a₂, Fin.append_left]
      exact PolarisedDeformation.df4.mem_of_map π (by rw [(RingHom.mem_ker).1 (hbk i)]; exact zero_mem _)
    · simp only [a₂, Fin.append_right, Function.comp]
      exact PolarisedDeformation.df4.mem_of_map π (by rw [hX']; exact hcm _)
  have mv : ∀ {A : CompleteNoetherianLocalAlgebra E} {Z : Set (Pt A)} {r}, r ∈ van A Z ↔ ∀ x ∈ Z, x r = 0 := by
    intro A Z r; simp [van]
  have hD : ∀ P : T, ∀ z ∈ van _ (Z P), f' P z ∈ van R Zs := fun P z hz =>
    mv.2 fun y hy => mv.1 hz _ (hy P)
  set I := van R Zs ⊔ Ideal.span (Set.range a₂)
  have hkI : RingHom.ker π ≤ I := by
    rw [hker]
    refine sup_le (iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun z hz =>
      Ideal.mem_sup_left (hD P z ((hZ P).2.2 hz))) ((Ideal.span_le).2 ?_)
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨Fin.castAdd _ i, Fin.append_left _ _ _⟩)
  have hXI : ∀ i, X' i ∈ I := fun i => Ideal.mem_sup_right (Ideal.subset_span
    ⟨Fin.natAdd _ (eq i), by simp [a₂, Fin.append_right]⟩)
  have hfin : Module.Finite (OE E) (R.R ⧸ I) := PolarisedDeformation.ca1.fin_quot hR.fd fun q hq hIq => by
    have hqm : q ≤ maximalIdeal R.R := le_maximalIdeal hq.ne_top
    let Bq := quotientCompleteLocal R q hqm
    have : IsDomain Bq.R := Ideal.Quotient.isDomain q
    let mq : R.R →ₐ[OE E] Bq.R := Ideal.Quotient.mkₐ (OE E) q
    have hmq : ∀ y, mq y = 0 ↔ y ∈ q := fun y => Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨ψ, hψ⟩ := PolarisedDeformation.df4.fac_ex π hπ mq fun j hj => (hmq j).2 (le_sup_left.trans hIq (hkI hj))
    have hB : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ Bq.R o = 0 := fun o h => by
      rw [← mq.commutes]; exact (hmq _).2 (le_sup_right.trans hIq (Ideal.subset_span ⟨o, h, rfl⟩))
    have hq0 : ∀ y, ψ (π y) = 0 → y ∈ q := fun y h => (hmq y).1 ((hψ y).symm.trans h)
    have hl : (l : Bq.R) = 0 := by
      have := hB (l : OE E) (by simpa using norm_l)
      simpa using this
    have hc0 : ∀ i, ψ (c i) = 0 := fun i => by
      rw [← hX', hψ]; exact (hmq _).2 (hIq (Ideal.mem_sup_left (hXI i)))
    have hint' := hint Bq _ _ _ inferInstance hl (globalLift_push_fixedDet hGL ψ)
      (fun P => PolarisedDeformation.df4.one_map ψ (hFr.2.1 P)) (PolarisedDeformation.df4.push_cls hCls ψ) fun P z hz => by
        rw [RingHom.mem_ker, AlgHom.comp_apply, ← hπf P, AlgHom.comp_apply, hψ]
        exact (hmq _).2 (hIq (Ideal.mem_sup_left (Ideal.mem_sup_left (hD P z hz))))
    have hmC := fib hFr hirr hR.fd hB hN₀ hN₁ h₀ h₁ ψ
      (fun g hg => by simpa [PolarisedDeformation.df4.tr_push] using hint' g hg) (hc0 (Sum.inl 0)) (hc0 (Sum.inl 1))
      (by have := hc0 (Sum.inl 2); simpa [c, sub_eq_zero] using this)
      fun P i j => hc0 (Sum.inr (P, i, j))
    exact fun m hm => hq0 m (hmC _ (map_max π hm))
  have hkd' : ((n + Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2)) + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R (van R Zs) := by
    refine le_trans ?_ hkd
    have : n + Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2)) + 1 ≤ g + ∑ v, e v + 1 := by
      rw [hm]
      generalize finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) = M at hcn hn
      omega
    exact_mod_cast this
  obtain ⟨y, hy⟩ := PolarisedDeformation.C.ptEx l E R (van R Zs) _ a₂ hR.fd ha₂ hkd' hfin
  obtain ⟨yC, hyC⟩ := PolarisedDeformation.df4.fac_ex π hπ y fun j hj => hy (hkI hj)
  refine pt_out hR.fd hR.inE hGL hCls yC fun P z hz => ?_
  have := hπf P
  rw [← hπf P, AlgHom.comp_apply, hyC]
  exact (RingHom.mem_ker).1 (hy (Ideal.mem_sup_left (hD P z hz)))
end TotallyRealModularity.H.o
end
end
section
namespace TotallyRealModularity.Q
theorem glob : Glob := fun _ _ _ _ _ _ _ h => by
  obtain ⟨R, ρ, hU⟩ := H.o.univ h
  exact H.o.frame h.fd hU
end TotallyRealModularity.Q
end
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
open TotallyRealModularity.OrdinaryLocalFamily
open TotallyRealModularity.NebentypusUnramifiedTwist (pu coe_sqrtInvUnit pu_sub_one_mem_ideal pu_mul_pu_mul_eq_one isHom_pu)
open TotallyRealModularity.Q (eO eQ wE IsPrimeToLOrderCharacter InE dI)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H.u
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def wU (w : G → (Ol l)ˣ) (E : Cf l) (g : G) : (OE E)ˣ := if h : IsUnit (wE w E g) then h.unit else 1

def eW (w : G → (Ol l)ˣ) (E : Cf l) (g : G) : (OE E)ˣ := eU E g * wU w E g

end TotallyRealModularity.H.u
end
end
