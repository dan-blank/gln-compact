import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.KhareWintenberger
import Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
import Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
open PolarisedDeformation (One)
noncomputable section
namespace TotallyRealModularity.Kw
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem cst_ex (C A : CompleteNoetherianLocalAlgebra E) (hA : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A.R o = 0) :
    ∃ κ : C.R →ₐ[OE E] A.R, ∀ m ∈ maximalIdeal C.R, κ m = 0 := by
  let h : OE E →ₐ[OE E] C.R ⧸ maximalIdeal C.R := Algebra.ofId _ _
  have hs : Function.Surjective h := fun c => by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨o, ho⟩ := C.res c
    exact ⟨o, (Ideal.Quotient.eq.2 ho).symm⟩
  obtain ⟨y, -⟩ := PolarisedDeformation.df4.fac_ex h hs (Algebra.ofId _ A.R) fun o ho =>
    hA o ((alg_mem C).1 (Ideal.Quotient.eq_zero_iff_mem.1 ho))
  refine ⟨y.comp (Ideal.Quotient.mkₐ _ _), fun m hm => ?_⟩
  rw [AlgHom.comp_apply, show Ideal.Quotient.mkₐ (OE E) (maximalIdeal C.R) m = 0 from
    Ideal.Quotient.eq_zero_iff_mem.2 hm, map_zero]

theorem tr_eq {C A : CompleteNoetherianLocalAlgebra E} [IsDomain A.R] (hA : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A.R o = 0)
    (ψ κ : C.R →ₐ[OE E] A.R) (hκ : ∀ m ∈ maximalIdeal C.R, κ m = 0) (c : C.R)
    (hi : IsIntegral (OE E) (ψ c)) : ψ c = κ c := by
  obtain ⟨o, ho⟩ := C.res c
  have h1 : κ c = algebraMap _ _ o := by
    have := hκ _ ho
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at this
  rw [h1, ← sub_eq_zero]
  refine PolarisedDeformation.df4.int_zero hA (hi.sub isIntegral_algebraMap) fun hu => ?_
  have := map_max ψ ho
  rw [map_sub, AlgHom.commutes] at this
  exact this hu

theorem span_lift {C : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} (r : Rep 2 C.R)
    (hs : Submodule.span C.R {X | ∃ g ∈ H, X = (r g).val} = ⊤) (X : Matrix (Fin 2) (Fin 2) C.R) :
    ∃ N ∈ Submodule.span (OE E) {X | ∃ g ∈ H, X = (r g).val},
      ∀ i j, (N - X) i j ∈ maximalIdeal C.R := by
  have hX : X ∈ Submodule.span C.R {X | ∃ g ∈ H, X = (r g).val} := hs ▸ Submodule.mem_top
  induction hX using Submodule.span_induction with
  | mem x hx => exact ⟨x, Submodule.subset_span hx, fun i j => by simp⟩
  | zero => exact ⟨0, zero_mem _, fun i j => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN, h⟩ := hx
    obtain ⟨N', hN', h'⟩ := hy
    refine ⟨N + N', add_mem hN hN', fun i j => ?_⟩
    have := add_mem (h i j) (h' i j)
    simp only [Matrix.sub_apply, Matrix.add_apply] at this ⊢
    convert this using 1; ring
  | smul c x _ hx =>
    obtain ⟨N, hN, h⟩ := hx
    obtain ⟨o, ho⟩ := C.res c
    refine ⟨o • N, Submodule.smul_mem _ _ hN, fun i j => ?_⟩
    have := add_mem (Ideal.mul_mem_left _ c (h i j)) (Ideal.mul_mem_right (N i j) _ (neg_mem ho))
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Algebra.smul_def, smul_eq_mul]
    rw [Matrix.sub_apply] at this
    convert this using 1; ring

theorem map_mul_eq_mul_map_of_mem_span {C A : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {r : Rep 2 C.R} (ψ κ : C.R →ₐ[OE E] A.R)
    (β : GL (Fin 2) A.R)
    (h : ∀ g ∈ H, push (ψ : C.R →+* A.R) r g = cj β (push (κ : C.R →+* A.R) r) g)
    {N : Matrix (Fin 2) (Fin 2) C.R} (hN : N ∈ Submodule.span (OE E) {X | ∃ g ∈ H, X = (r g).val}) :
    N.map ψ * β.val = β.val * N.map κ := by
  induction hN using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    have : push (ψ : C.R →+* A.R) r g * β = β * push (κ : C.R →+* A.R) r g := by
      rw [h g hg, cj]; group
    exact congrArg Units.val this
  | zero => simp
  | add x y _ _ hx hy =>
    have e : ∀ f : C.R →ₐ[OE E] A.R, (x + y).map f = x.map f + y.map f := fun f => by
      ext i j; simp
    rw [e, e, add_mul, mul_add, hx, hy]
  | smul o x _ hx =>
    have e : ∀ f : C.R →ₐ[OE E] A.R, (o • x).map f = o • x.map f := fun f => by
      ext i j; simp
    rw [e, e, Matrix.smul_mul, Matrix.mul_smul, hx]

theorem map_cst {C A : CompleteNoetherianLocalAlgebra E} (κ : C.R →ₐ[OE E] A.R) (hκ : ∀ m ∈ maximalIdeal C.R, κ m = 0)
    {N X : Matrix (Fin 2) (Fin 2) C.R} (h : ∀ i j, (N - X) i j ∈ maximalIdeal C.R) :
    N.map κ = X.map κ := by
  ext i j
  have := hκ _ (h i j)
  rwa [Matrix.sub_apply, map_sub, sub_eq_zero] at this

theorem scal {A : Type} [CommRing A] [IsDomain A] {B X Y : Matrix (Fin 2) (Fin 2) A} (h0 : B 0 0 ≠ 0)
    (h1 : B 1 1 ≠ 0) (hX01 : X 0 1 = 0) (hX10 : X 1 0 = 0) (hY : Y 0 1 = 1)
    (hX : X * B = B * !![1, 0; 0, 0]) (hYe : Y * B = B * !![0, 1; 0, 0]) :
    B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 0 0 = B 1 1 := by
  have hx : X 0 0 * B 0 0 = B 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hX01] using congrFun (congrFun hX 0) 0
  have x1 : X 0 0 = 1 := mul_right_cancel₀ h0 (by rw [hx, one_mul])
  have b01 : X 0 0 * B 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hX01] using congrFun (congrFun hX 0) 1
  rw [x1, one_mul] at b01
  have hy : X 1 1 * B 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hX10] using congrFun (congrFun hX 1) 1
  have x11 : X 1 1 = 0 := (mul_eq_zero.1 hy).resolve_right h1
  have b10 : X 1 1 * B 1 0 = B 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hX10] using congrFun (congrFun hX 1) 0
  rw [x11, zero_mul] at b10
  have hb : Y 0 0 * B 0 1 + Y 0 1 * B 1 1 = B 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hYe 0) 1
  rw [b01, hY, mul_zero, zero_add, one_mul] at hb
  exact ⟨b01, b10.symm, hb.symm⟩

theorem ent_mul {A : Type} [CommRing A] {I : Ideal A} {n : ℕ} (X Y M : Matrix (Fin n) (Fin n) A)
    (h : ∀ i j, M i j ∈ I) (i j) : (X * M * Y) i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun b _ =>
    Ideal.mul_mem_left _ _ (h b a))

theorem isLift_conj_of_residually_one {ρb : Rep 2 (kl l)} {H : Subgroup G} {C : CompleteNoetherianLocalAlgebra E} {r : Rep 2 C.R}
    (h : IsLift E H ρb (maximalIdeal C.R) r) {β : GL (Fin 2) C.R} (hβ : One C β) :
    IsLift E H ρb (maximalIdeal C.R) (cj β r) := by
  refine ⟨fun x hx y hy => ?_, fun N => ?_, fun g hg => ?_⟩
  · simp only [cj, h.hom x hx y hy]; group
  · obtain ⟨U, hU, h1⟩ := h.cont N
    refine ⟨U, hU, fun g hg hg' i j => ?_⟩
    have : ((cj β r g).val - 1) = β.val * ((r g).val - 1) * β⁻¹.val := by
      simp only [cj, Units.val_mul, mul_sub, sub_mul, mul_one]
      rw [Units.mul_inv]
    rw [this]
    exact ent_mul _ _ _ (h1 g hg hg') i j
  · refine (red_iff C _ _).2 ?_
    have hb : Matrix.GeneralLinearGroup.map (rr C) β = 1 := by
      ext i j
      have h2 : rr C ((β.val - 1) i j) = 0 := (RingHom.mem_ker).1 ((ker_residueMap C).symm ▸ hβ i j)
      rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h2
      simpa [Matrix.one_apply, apply_ite (rr C)] using h2
    rw [cj, map_mul, map_mul, map_inv, hb, inv_one, one_mul, mul_one, PolarisedDeformation.df1.red_eq h hg]

variable {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

theorem khareWintenberger_globalLift_push {C A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 C.R} (h : KhareWintenbergerLifts.FixedDeterminantLift F T ρb C r) (f : C.R →ₐ[OE E] A.R) :
    KhareWintenbergerLifts.FixedDeterminantLift F T ρb A (push (f : C.R →+* A.R) r) := by
  refine ⟨lift_push h.lift f fun m hm => map_max f hm, fun g hg => ?_, fun P hP hO g hg => ?_⟩
  · have := congrArg f (h.det g hg)
    rw [map_mul, AlgHom.commutes, map_one] at this
    rw [← this]
    congr 1
    exact (RingHom.map_det (f : C.R →+* A.R) _).symm
  · simp [push, h.unr P hP hO g hg]

theorem fib {C A : CompleteNoetherianLocalAlgebra E} [IsDomain A.R] {r : Rep 2 C.R} {γ : T → GL (Fin 2) C.R}
    (hFr : KhareWintenbergerLifts.IsFr F T ρb C r γ) (hI : Irr (Gal F) ρb) (fd : FiniteDimensional ℚ_[l] E)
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
  have gκ := khareWintenberger_globalLift_push (A := A) hFr.1 κ
  obtain ⟨β, hβ, hc⟩ := (PolarisedDeformation.D.schur l 2 E (Gal F) ρb A (push (κ : C.R →+* A.R) r) fd two_pos hI gκ.lift).2.2
    _ (khareWintenberger_globalLift_push (A := A) hFr.1 ψ).lift fun g hg => by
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

end TotallyRealModularity.Kw
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Module
open PolarisedDeformation (One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim lam loI IsCop Ad)
noncomputable section
namespace TotallyRealModularity.Kw
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

theorem pt_out {C : CompleteNoetherianLocalAlgebra E} {r : Rep 2 C.R} {γ : T → GL (Fin 2) C.R} {Rv : T → CompleteNoetherianLocalAlgebra E}
    {ρv : ∀ P, Rep 2 (Rv P).R} {f : ∀ P, (Rv P).R →ₐ[OE E] C.R} {Z : ∀ P, Set (Pt (Rv P))}
    (fd : FiniteDimensional ℚ_[l] E) (hG : KhareWintenbergerLifts.FixedDeterminantLift F T ρb C r) (hC : Cls F ρv r γ f) (yC : Pt C)
    (hv : ∀ P, ∀ z ∈ van _ (Z P), yC (f P z) = 0) :
    ∃ σ ∈ Lifts (Gal F) ρb, (∀ g ∈ Gal F, eps l g * (gen σ g).val.det = 1) ∧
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

theorem main : KhareWintenbergerLifts.T.KhareWintenbergerImplication := by
  intro hGl hAd hPr hCn hOb l _ E F T ρb hR Rv ρv Z e hL hZ hsum hint
  obtain ⟨C, r, γ, hFr⟩ := hGl l E F T ρb hR
  obtain ⟨D, a, a', B, hIA, hSet, hrk, hH0, hfr⟩ := hAd l E F T ρb hR
  have hGL := hFr.1
  have hirr : Irr (Gal F) ρb := fun V hV => hR.irr V fun h hh v hv => hV h hh.1 v hv
  have hlift : ∀ P : T, IsLift E (loc F P.1) ρb (maximalIdeal C.R) (cj (γ P) r) := fun P =>
    isLift_conj_of_residually_one (PolarisedDeformation.df4.lift_mono hGL.lift inf_le_right) (hFr.2.1 P)
  choose f hf _ using fun P : T => (hL P).2 C (cj (γ P) r) (hlift P)
  have hCls : Cls F ρv r γ f := fun P g hg => hf P g hg
  obtain ⟨g, R, f', x, π, hcop, hπ, hπf, hk2, hmx⟩ := hPr l E T Rv C f hR.fd
  have hcn := hCn l E F T ρb hR D a Rv ρv C r γ f g (fun i => π (x i)) hIA hL hFr hCls hmx
  obtain ⟨n, b, hker, hn⟩ := hOb l E F T ρb hR D a a' B Rv ρv C r γ f g R f' x π hIA hSet hrk hH0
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
    have hint' := hint Bq _ _ _ inferInstance hl (khareWintenberger_globalLift_push hGL ψ)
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
  refine pt_out hR.fd hGL hCls yC fun P z hz => ?_
  have := hπf P
  rw [← hπf P, AlgHom.comp_apply, hyC]
  exact (RingHom.mem_ker).1 (hy (Ideal.mem_sup_left (hD P z hz)))
end TotallyRealModularity.Kw
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df4 TotallyRealModularity.KhareWintenbergerLifts Module

namespace TotallyRealModularity.GlobalRingFibre
section
variable {A B k η : Type} [CommRing A] [CommRing B] [Field k] (S : SquareZeroExtension₄ η A k)
abbrev dt : GL (Fin 2) A →* Aˣ := Matrix.GeneralLinearGroup.det
theorem det_I (v : η → Matrix (Fin 2) (Fin 2) k) :
    (dt (S.I v)).val = 1 + S.κ fun m => (v m).trace := by
  have z : ∀ s t, S.κ s * S.κ t = 0 := fun s t => by rw [S.mul, S.zero, zero_smul, map_zero]
  have : (fun m => (v m).trace) = (fun m => v m 0 0) + fun m => v m 1 1 :=
    funext fun m => Matrix.trace_fin_two _
  change (1 + S.KernelMatrixMap v).det = _
  rw [Matrix.det_fin_two, this, map_add]
  simp only [Matrix.add_apply, SquareZeroExtension₄.KM_apply_eq_kappa, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
    Matrix.one_apply_ne one_ne_zero, zero_add, mul_add, add_mul, z]
  ring
def io (v : η → M0 k) : GL (Fin 2) A := S.I fun m => (v m).1
theorem dt_io_eq_one (v : η → M0 k) : dt (io S v) = 1 := Units.ext (by
  rw [io, det_I, show (fun m => (v m).1.trace) = 0 from funext fun m => (v m).2, map_zero, add_zero]; rfl)
theorem dt_gm_val_eq_map (p : A →+* B) (X : GL (Fin 2) A) : (dt (gm p X)).val = p (dt X).val :=
  (RingHom.map_det p X.val).symm
def pd (p : A →+* B) : GL (Fin 2) A →* GL (Fin 2) B × Aˣ := (gm p).prod dt
theorem map_eq_one_iff_mem_range (hi : Function.Injective S.κ) (p : A →+* B) (h : ∀ x, p x = 0 ↔ x ∈ Set.range S.κ)
    (X : GL (Fin 2) A) : pd p X = 1 ↔ X ∈ Set.range (io S) := by
  constructor
  · intro e
    obtain ⟨v, rfl⟩ := (S.ker_I p h X).1 (congrArg Prod.fst e)
    have e2 : (dt (S.I v)).val = 1 := congrArg (fun x => x.2.val) e
    rw [det_I, add_eq_left, ← map_zero S.κ] at e2
    exact ⟨fun m => ⟨v m, congrFun (hi e2) m⟩, rfl⟩
  · rintro ⟨v, rfl⟩
    exact Prod.ext ((S.ker_I p h _).2 ⟨_, rfl⟩) (dt_io_eq_one S v)
theorem mem_of_ker_eq_range_of_surjective (p : A →+* B) (h : ∀ x, p x = 0 ↔ x ∈ Set.range S.κ)
    (hs : Function.Surjective (gm (a := 2) p)) (Y : GL (Fin 2) B) (u : Aˣ) (e : (dt Y).val = p u.val) :
    (Y, u) ∈ (pd p).range := by
  obtain ⟨X, rfl⟩ := hs Y
  obtain ⟨t, ht⟩ := (h ((u * (dt X)⁻¹).val - 1)).1 (by
    rw [map_sub, Units.val_mul, map_mul, ← e, dt_gm_val_eq_map, ← map_mul, Units.mul_inv, sub_self])
  refine ⟨S.I (fun m => !![t m, 0; 0, 0]) * X, Prod.ext ?_ ?_⟩
  · change gm p _ = gm p X
    rw [map_mul, (S.ker_I p h _).2 ⟨_, rfl⟩, one_mul]
  · change dt _ = u
    rw [map_mul, ← eq_mul_inv_iff_mul_eq]
    refine Units.ext ?_
    rw [det_I, ← eq_sub_iff_add_eq', ← ht]
    congr 1; ext m; simp
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)} {T : Finset (Ideal Zb)}

end TotallyRealModularity.GlobalRingFibre
end
