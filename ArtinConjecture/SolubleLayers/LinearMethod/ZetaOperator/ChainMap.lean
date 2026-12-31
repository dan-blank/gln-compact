import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.SlantProduct.HeckeCorrespondences
import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.SlantProduct.InhomogeneousCochains
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
variable {K : Type} [Field K] [NumberField K] {N r : ℕ} {R δ δ' δ'' A I I' : Type} [CommRing R] [AddCommGroup A]
  [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] [Fintype δ''] [DecidableEq δ'']
  {L : Level K N R δ} {L' : Level K N R δ'} {L'' : Level K N R δ''} {f : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N} {k : Ker K N R δ δ'} {η : AdelicCochain K N R δ'}

theorem exists_cap_eq (f : Chain K N) (s : List (GL (Fin N) K)) :
    ∃ (n : ℕ) (m : Fin n → ℤ) (s' : Fin n → List (GL (Fin N) K)) (t : Fin n → List (GL (Fin N) K × GL (Fin N) K)) (a' : Fin n → FiniteAdelicGeneralLinear₂ K N),
      (∀ i, (s' i).length = s.length) ∧ ∀ (R δ δ' : Type) [CommRing R] [Fintype δ'] (k : Ker K N R δ δ') η a,
        cap f k η s a = ∑ i, m i • (η (s' i) (a' i) ᵥ* k (t i) a (a' i)) := Slant.exists_cap_eq f s

theorem IsKer.isCo_cap (hk : IsKer L L' r k) (f : Chain K N) (η : AdelicCochain K N R δ') : L.IsCo (cap f k η) := Slant.isCo_cap hk f η

theorem IsKer.cob_cap (hk : IsKer L L' (top K N) k) (closed : cob k = 0) (hf : IsFund f) (hη : L'.IsCo η) :
    cob (cap (f L'.U) k η) = cap (f L'.U) k (cob η) := Slant.cob_cap hk closed hf hη

theorem IsCor.isCo_hecke {h} (hh : IsCor L L' h) (hη : L'.IsCo η) : L.IsCo (hecke L'.U h η) := Slant.isCo_hecke hh hη

theorem IsCor.cob_hecke {h} (hh : IsCor L L' h) (η : AdelicCochain K N R δ') : cob (hecke L'.U h η) = hecke L'.U h (cob η) := Slant.cob_hecke hh η

theorem IsCor.hecke_cap {h} (hh : IsCor L'' L h) (f : Chain K N) (k : Ker K N R δ δ') (η : AdelicCochain K N R δ') :
    hecke L.U h (cap f k η) = cap f (fun t a a' => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ L.U, k t (a * x.out) a' * h x.out) η := Slant.hecke_cap hh f k η

theorem IsCor.cap_hecke {h} (hh : IsCor L' L'' h) (hk : IsKer L L' (top K N) k) (closed : cob k = 0) (hf : IsFund f) :
    NullHtpy L L'' fun η => cap (f L'.U) k (hecke L''.U h η) -
      cap (f L''.U) (fun t a a'' => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ L'.U, h x.out⁻¹ * k t a (a'' * x.out)) η := Slant.cap_hecke hh hk closed hf

variable {ρ : Representation R L.U (δ → R)} {ρ' : Representation R L'.U (δ' → R)}

theorem Slant.maximal : IsCompact {g : FiniteAdelicGeneralLinear₂ K N | ∀ w, cpt w g ∈ RamanujanSelberg.KO w N} ∧ IsOpen {g : FiniteAdelicGeneralLinear₂ K N | ∀ w, cpt w g ∈ RamanujanSelberg.KO w N} := by
  let O : Subring (FiniteAdeles₈ K) := ⨅ w : RamanujanSelberg.Pl K, (w.adicCompletionIntegers K).toSubring.comap
    (RestrictedProduct.evalRingHom (fun u : RamanujanSelberg.Pl K => u.adicCompletion K) w)
  have mem : ∀ x, x ∈ O ↔ ∀ w, Valued.v (x w) ≤ 1 := fun x => Subring.mem_iInf
  let M := (O.matrix (n := Fin N)).toSubmonoid
  have e : {g : FiniteAdelicGeneralLinear₂ K N | ∀ w, cpt w g ∈ RamanujanSelberg.KO w N} = M.units := Set.ext fun g => by
    have half : ∀ g : FiniteAdelicGeneralLinear₂ K N, (∀ w, cpt w g ∈ RamanujanSelberg.KO w N) → g.val ∈ M := fun g h i j => (mem _).2 fun w => by
      obtain ⟨x, e⟩ := h w
      exact (congrArg (fun g : GL (Fin N) (w.adicCompletion K) => Valued.v (g.val i j)) e).ge.trans (x.val i j).2
    refine ⟨fun h => ⟨half g h, half g⁻¹ fun w => (cpt w).map_inv g ▸ inv_mem (h w)⟩, fun h w => ?_⟩
    have inj : Function.Injective ((w.adicCompletionIntegers K).subtype.mapMatrix (m := Fin N)) := Matrix.map_injective Subtype.val_injective
    exact ⟨⟨.of fun i j => ⟨_, (mem _).1 (h.1 i j) w⟩, .of fun i j => ⟨_, (mem _).1 (h.2 i j) w⟩,
      inj (by rw [map_mul, map_one]; exact (cpt w g).3), inj (by rw [map_mul, map_one]; exact (cpt w g).4)⟩, rfl⟩
  have b : SetLike.coe M = (Set.univ.pi fun _ => Z.K.box .univ 0 (1 : K) : Set (Fin N → Fin N → FiniteAdeles₈ K)) :=
    Set.ext (α := Fin N → Fin N → FiniteAdeles₈ K) fun x => show (∀ i j, x i j ∈ O) ↔ _ by
      simp [mem, Z.K.box, show ∀ w, (0 : FiniteAdeles₈ K) w = 0 from fun _ => rfl]
  rw [e]
  exact ⟨Submonoid.units_isCompact (b ▸ isCompact_univ_pi fun _ => Z.K.isCompact_box ..),
    Submonoid.isOpen_units (b ▸ isOpen_set_pi Set.finite_univ fun _ _ => (Z.K.isClopen_box _ _ one_ne_zero).2)⟩

theorem isNeat_of_isLevel {K : IntermediateField ℚ Qb} [NumberField K] {S : Set (RamanujanSelberg.Pl K)} (hS : S.Finite) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {ϰ : U →* Rˣ} (h : ArtinGalois.Z.IsLevelK S U ϰ) :
    IsNeat U := by
  obtain ⟨J, J', hJ, out, ⟨v, free⟩, mem, -⟩ := h
  have o : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N)) := by
    have c : ∀ w : RamanujanSelberg.Pl K, Continuous (cpt (N := N) w) := fun w => Continuous.units_map _ (continuous_id.matrix_map (RestrictedProduct.continuous_eval w))
    refine (congrArg IsOpen (Set.ext fun g => .trans ?_ (mem g).symm)).mp (Slant.maximal.2.inter (hS.isOpen_biInter fun w _ => (hJ w).1.preimage (c w)))
    exact ⟨fun h w => (em (w ∈ S)).elim (Set.mem_iInter₂.1 h.2 w) fun n => (out w n).ge (h.1 w),
      fun h => ⟨fun w => (hJ w).2.1 (h w), Set.mem_iInter₂.2 fun w _ => h w⟩⟩
  refine ⟨o, Slant.maximal.1.of_isClosed_subset (U.isClosed_of_isOpen o) fun g h w => (hJ w).2.1 ((mem g).1 h w), fun γ a m fin => ?_⟩
  have e := free _ ((mem _).1 m v) ((cpt v).isOfFinOrder ((MulAut.conj a).symm.toMonoidHom.isOfFinOrder ((iK K N).isOfFinOrder fin)))
  replace e : cpt v (iK K N γ) = cpt v (iK K N 1) := by
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one, right_eq_mul] at e; rw [e, map_one, map_one]
  exact Units.ext (Matrix.map_injective ((RestrictedProduct.evalRingHom (fun u : RamanujanSelberg.Pl K => u.adicCompletion K) v).comp (algebraMap K (FiniteAdeles₈ K))).injective
    (congrArg Units.val e))

end ArtinSoluble.L.Op
