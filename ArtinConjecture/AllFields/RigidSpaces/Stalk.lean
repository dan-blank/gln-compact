import ArtinConjecture.AllFields.RigidSpaces.Stalk.FlatLocalMaps
import ArtinConjecture.AllFields.RigidSpaces.Stalk.Existence
import ArtinConjecture.AllFields.RigidSpaces.Stalk.SerreNormality
namespace ArtinAllFields
open IsLocalRing ArtinSoluble

variable {p : ℕ} [Fact p.Prime] {A B S S' K : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing S'] [Field K]

theorem IsStalk.unique [CharP K p] {f : A →+* S} {f' : A →+* S'} {r : S →+* K} {r' : S' →+* K} (h : IsStalk p f r) (h' : IsStalk p f' r')
    (e : r.comp f = r'.comp f') : ∃ g : S ≃+* S', (∀ a, g (f a) = f' a) ∧ ∀ s, r' (g s) = r s :=
  have := h.cnl
  have := h'.cnl
  (Stalk.unique h.etale h'.etale h.surj h'.surj e).imp fun _ k => ⟨RingHom.congr_fun k.1, RingHom.congr_fun k.2⟩

variable [IsNoetherianRing A] [FFinite p A]

variable (p) in
theorem exists_isStalk [CharP K p] [PerfectRing K p] (x : A →+* K) :
    ∃ (S : Type) (_ : CommRing S) (f : A →+* S) (r : S →+* K), IsStalk p f r ∧ r.comp f = x :=
  let ⟨S, _, f, r, h, e, _⟩ := Stalk.good p x
  ⟨S, _, f, r, h, e⟩

theorem PEtale.isStalk [CharP K p] [PerfectRing K p] [CA.IsCNL S] {f : A →+* S} {r : S →+* K} (h : PEtale p f)
    (su : Function.Surjective r) : IsStalk p f r := (Stalk.isStalk h su).1

theorem Stalk.cover [CharP K p] [PerfectRing K p] [IsLocalRing A] [CA.IsCNL S] {f : A →+* S} {r : S →+* K} (h : PEtale p f)
    (su : Function.Surjective r) (l : IsLocalHom (r.comp f)) : Cover f := by
  obtain ⟨s, reg⟩ := isStalk h su
  rw [RingHom.ker_eq_comap_bot, ← maximalIdeal_eq_bot, maximalIdeal_comap] at reg
  exact ⟨isLocalHom_of_comp f r, s.flat, reg⟩

theorem IsPatch.exists_isStalk [CharP K p] [PerfectRing K p] {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {δ : Γ →* A}
    (h : IsPatch p δ) (x : A →+* K) :
    ∃ f : A →+* Iwasawa (WittVector p K) Γ, IsStalk p f (WittVector.constantCoeff.comp (Iwasawa.aug _ Γ).toRingHom) ∧
      (∀ a, WittVector.constantCoeff (Iwasawa.aug _ Γ (f a)) = x a) ∧
      ∀ g, f (δ g) = algebraMap _ _ (WittVector.teichmuller p (x (δ g))) * Iwasawa.of _ g := by
  have := Stalk.wittVector_isCompleteNoetherianLocal p K
  have : PComplete p (WittVector p K) := ⟨inferInstance⟩
  have : CA.IsCNL (Iwasawa (WittVector p K) Γ) := {}
  obtain ⟨χ, pa, hχ⟩ : ∃ χ : Γ →* Iwasawa (WittVector p K) Γ, IsPatch p χ ∧
      ∀ g, χ g = algebraMap _ _ (WittVector.teichmuller p (x (δ g))) * Iwasawa.of _ g :=
    ⟨_, (Stalk.patch_twist (PEtale.wittVector p K) ((WittVector.teichmuller p).comp (x.toMonoidHom.comp δ))).comp
      (PEtale.iwasawa p _ Γ), fun g => by simp [Algebra.smul_def]⟩
  let r := WittVector.constantCoeff.comp (Iwasawa.aug (WittVector p K) Γ).toRingHom
  have su : Function.Surjective r := fun k => ⟨algebraMap _ _ (WittVector.teichmuller p k), by simp [r]⟩
  have := Stalk.complete_ker r
  obtain ⟨f, ⟨a, b⟩, -⟩ := h.lift r su (by simp) χ x (by simp [r, hχ])
  exact ⟨f, (h.etale (g := f) (by rwa [show f.toMonoidHom.comp δ = χ from MonoidHom.ext a])).isStalk su, RingHom.congr_fun b,
    fun g => (a g).trans (hχ g)⟩

variable [IsNoetherianRing B] [FFinite p B] {f : A →+* B}

theorem Stalk.exists_cover [IsLocalRing B] (h : PEtale p f) (hp : (p : B) ∈ maximalIdeal B) :
    ∃ (S : Type) (_ : CommRing S) (_ : CA.IsCNL S) (g : B →+* S), Cover g ∧ (g.comp f).Flat ∧
      ∀ [IsLocalRing A] [IsLocalHom f], Cover (g.comp f) := by
  have : CharP (ResidueField B) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 hp)
  obtain ⟨S, _, g, r, s, e⟩ := exists_isStalk p ((algebraMap _ (AlgebraicClosure (ResidueField B))).comp (residue B))
  have := s.cnl
  have l : IsLocalHom (r.comp g) := by rw [e]; infer_instance
  exact ⟨S, _, this, g, cover s.etale s.surj l, ((s.etale.comp h).isStalk s.surj).flat,
    cover (s.etale.comp h) s.surj (RingHom.isLocalHom_comp (r.comp g) f)⟩

omit [Fact p.Prime] [IsNoetherianRing A] [FFinite p A] [IsNoetherianRing B] [FFinite p B] in
theorem Stalk.etale_local (h : PEtale p f) (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime] (e : P = Q.comap f) :
    PEtale p (Localization.localRingHom P Q f e) := by
  refine PEtale.of_comp ?_ (etale_loc P.primeCompl)
  convert (etale_loc Q.primeCompl).comp h using 1
  ext; simp

theorem PEtale.flat (h : PEtale p f) (hp : (p : B) ∈ Ideal.jacobson ⊥) : f.Flat := by
  algebraize [f]
  refine Module.flat_of_isLocalized_maximal B B (fun P => Localization.AtPrime P) (fun P => Algebra.linearMap B _) fun Q m => ?_
  obtain ⟨S, _, _, g, c, fl, -⟩ := Stalk.exists_cover ((Stalk.etale_loc Q.primeCompl).comp h) (by
    rw [← map_natCast (algebraMap B _), IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
    exact Ideal.mem_sInf.1 hp ⟨bot_le, m⟩)
  exact RingHom.flat_algebraMap_iff.1 (c.flat_of_comp fl)

theorem PEtale.regular_iff [IsLocalRing A] [IsLocalRing B] [IsLocalHom f] (h : PEtale p f) (hp : (p : B) ∈ maximalIdeal B) :
    IsRegularLocalRing B ↔ IsRegularLocalRing A := by
  obtain ⟨S, _, _, g, c, -, d⟩ := Stalk.exists_cover h hp
  exact c.regular_iff.symm.trans d.regular_iff

theorem PEtale.isCohenMacaulay_of_pEtale_of_mem_jacobson [IsCM A] (h : PEtale p f) (hp : (p : B) ∈ Ideal.jacobson ⊥) : IsCM B := by
  refine .of_maximal fun Q m => ?_
  obtain ⟨S, _, _, g, c, -, d⟩ := Stalk.exists_cover (Stalk.etale_local h (Q.comap f) Q rfl) (by
    rw [← map_natCast (algebraMap B _), IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
    exact Ideal.mem_sInf.1 hp ⟨bot_le, m⟩)
  exact c.isCohenMacaulay_iff_of_cover.1 (d.isCohenMacaulay_iff_of_cover.2 inferInstance)

theorem Stalk.normalAt [CharP A p] (h : PEtale p f) (Q : Ideal B) [Q.IsPrime] (reg : IsRegularLocalRing (Localization.AtPrime (Q.comap f))) :
    NormalAt Q := by
  have := ((etale_local h (Q.comap f) Q rfl).regular_iff (by
    rw [← map_natCast ((algebraMap B _).comp f), CharP.cast_eq_zero, map_zero]; exact zero_mem _)).2 reg
  have := RegularLocalRings.ufd (Localization.AtPrime Q)
  have := RegularLocalRings.isDomain (Localization.AtPrime Q)
  exact ⟨this, inferInstance⟩

theorem PEtale.normal [CharP A p] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing B] (h : PEtale p f) :
    IsDomain B ∧ IsIntegrallyClosed B :=
  let := f.toAlgebra
  have : Module.Flat A B := h.flat (by rw [← map_natCast f, CharP.cast_eq_zero, map_zero]; exact zero_mem _)
  Stalk.normal_of_flat (A := A) (Stalk.normalAt h)

end ArtinAllFields
