import GaussianModel.SteinbergRankThree.Surface.RationalFrames.Restriction
import GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
import GaussianModel.SteinbergRankThree.Surface.Extension.ConstantChange
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω₀ : Lin} [Tensor Ω] [Tensor Ω₀] {G : HaarGroup} {P ι : Type} [MulAction G P] [Finite ι] {Q : SubMulAction G P} {j : SitedFieldEmbedding Ω₀ Ω}
  {T T' : Frame Ω G P} {U U' : Frame Ω₀ G Q} {ψ : Profile G}

variable (j U T) in
structure Frame.Under : Prop where
  eq : U.map j = T.restrict Q

namespace Frame.Under

theorem block {T : ι → Frame Ω G P} {U : ι → Frame Ω₀ G Q} (h : ∀ i, Under j (T i) (U i)) (ψ x) : j (block U ψ x) = block T ψ x.1 := by
  have (i) (ψ) : j ((U i).K x ψ) = (T i).K x ψ := congr($((h i).eq).K x ψ)
  simp [Frame.block, this]

variable (h : Under j T U)
include h

theorem space : j U.space = T.space := congr($(h.eq).space)
theorem K (x ψ) : j (U.K x ψ) = T.K x ψ := congr($(h.eq).K x ψ)
theorem width : U.width = T.width := congr($(h.eq).width)
theorem sites : U.sites = T.sites := congr($(h.eq).sites)
theorem translate (g) : Under j (T.translate g) (U.translate g) := ⟨congr($(h.eq).translate g)⟩
theorem move (g) : Under j (T.move g) (U.move g) := ⟨(map_move ..).trans congr($(h.eq).move g)⟩
theorem unique (k : Under j T U') : U = U' := map_injective j (h.eq.trans k.eq.symm)

end Frame.Under

namespace Surface
variable [Complete Ω] [Complete Ω₀] {S : Surface Ω G P} {S₀ : Surface Ω₀ G Q} {F : S.Ground}

structure Under (j : SitedFieldEmbedding Ω₀ Ω) (S₀ : Surface Ω₀ G Q) (F : S.Ground) : Prop where
  bound_eq : S₀.bound = S.bound
  nhd_eq : S₀.nhd = S.nhd
  dense : ∃ᶠ x in S.generic, x ∈ Q
  const_le : F.const ≤ j.range
  up {U : _} : U ∈ S₀.frames → ∃ T ∈ F.frames, Frame.Under j T U
  down {T : _} : T ∈ F.frames → ∃ U ∈ S₀.frames, Frame.Under j T U

theorem Ground.exists_under [IsRich Ω] {N : SubField Ω} (q : ∃ᶠ x in S.generic, x ∈ Q) (c : IsConnected F.frames) (g : S.HasGrids ((↑) : Q → P))
    (l : ∀ x ∈ Q, F.adjoin x ≤ N) : ∃ S₀ : Surface N.lin G Q, Under N.incl S₀ F := by
  have k : F.const ≤ N := have ⟨x, m⟩ := q.exists; (F.const_le_adjoin x).trans (l x m)
  have d {T} (m : T ∈ F.frames) := (T.restrict Q).exists_descent (k (F.const_space m)) fun x ψ => l x x.2 (F.adjoin_K m x ψ)
  obtain ⟨S₁, a, b, e⟩ := F.exists_restrict q c g
  obtain ⟨S₀, a', b', f⟩ := S₁.exists_transfer N.incl (.id _) (Set.image_preimage_eq_of_subset (e.trans_subset (Set.image_subset_iff.2 fun _ => d))).symm
  replace f := f.trans (Set.image_id _)
  rw [e] at f
  exact ⟨S₀, a'.trans a, b'.trans b, q, by simpa, fun m => have ⟨T, m, e⟩ := f.le m; ⟨T, m, ⟨e.symm⟩⟩,
    fun m => have ⟨U, e⟩ := d m; ⟨U, f.ge ⟨_, m, e.symm⟩, ⟨e⟩⟩⟩

namespace Under
variable (h : Under j S₀ F)
include h

theorem fits_iff (m : T ∈ F.frames) (n : U ∈ S₀.frames) (u : Frame.Under j T U) : S₀.Fits U ψ ↔ S.Fits T ψ :=
  ⟨fun f => ⟨F.subset m, h.nhd_eq ▸ f.small, h.bound_eq ▸ u.width ▸ f.wide⟩, fun f => ⟨n, h.nhd_eq ▸ f.small, h.bound_eq ▸ u.width ▸ f.wide⟩⟩

theorem comap_generic : S.generic.comap ((↑) : Q → P) ≤ S₀.generic := by
  conv_rhs => unfold generic
  simp only [le_iInf_iff, le_principal_iff]
  intro n U ψ f X ε p
  choose T m u using fun i => h.up (f i).mem
  refine ⟨_, mem_iInf_of_mem n <| mem_iInf_of_mem T <| mem_iInf_of_mem ψ <| mem_iInf_of_mem (fun i => (h.fits_iff (m i) (f i).mem (u i)).1 (f i)) <|
    mem_iInf_of_mem (j X) <| mem_iInf_of_mem ε <| mem_iInf_of_mem p (mem_principal_self _), fun x k y => ?_⟩
  simpa only [← Frame.Under.block u, Emb.excess_hom_eq] using k y

theorem frequently {p : Q → Prop} (k : ∃ᶠ x in S.generic, ∃ y : Q, y.1 = x ∧ p y) : ∃ᶠ y in S₀.generic, p y :=
  (frequently_comap.2 k).filter_mono h.comap_generic

variable [IsRich Ω]

theorem D (u : Frame.Under j T U) (u' : Frame.Under j T' U') (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites) :
    j (U.D U' ψ) = T.D T' ψ := by
  rw [← Frame.D_map, u.eq, u'.eq, D_restrict h.dense f f' d]

@[simps const frames] def ground : S₀.Ground where
  const := F.const.preimage j
  frames := S₀.frames
  rich := .of_image j <| by
    convert F.rich
    exact le_antisymm ((SubField.gc j).l_u_le _) fun _ _ X c => by obtain ⟨Y, -, rfl⟩ := h.const_le c; exact ⟨Y, c, rfl⟩
  subset := le_rfl
  exists_frame := S₀.exists_frame
  translate_mem := S₀.translate_mem
  move_mem := S₀.move_mem
  const_space n := have ⟨_, m, u⟩ := h.up n; SubField.preimage_apply.2 (u.space ▸ F.const_space m)
  const_D n n' d f f' := by
    obtain ⟨T, m, u⟩ := h.up n; obtain ⟨T', m', u'⟩ := h.up n'
    rw [h.fits_iff m n u] at f; rw [h.fits_iff m' n' u'] at f'; rw [u.sites, u'.sites] at d
    rw [SubField.preimage_apply, h.D u u' f f' d]; exact F.const_D m m' d f f'

theorem exists_down : ∃ f : F.Hom h.ground, (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F.const X → j (f.emb X) = X) ∧
    ∀ T ∈ F.frames, Frame.Under j T (f.frame T) := by
  have : Nonempty (Frame Ω₀ G Q) := (S₀.exists_frame one_pos).nonempty
  choose! U n u using @h.down
  have e {ι : Type} [Finite ι] {X : Ω.Sub ι} (c : F.const X) : j (j.invOn.restrict h.const_le X) = X := j.apply_invOn (h.const_le c)
  exact ⟨⟨j.invOn.restrict h.const_le, @U, fun c => SubField.preimage_apply.2 ((e c).symm ▸ c), n, fun m => by simp [(u m).width], fun m => (u m).sites,
    fun m g => (u (F.translate_mem m g)).unique ((u m).translate g), fun m g => (u (F.move_mem m g)).unique ((u m).move g),
    fun m => j.eq_iff.1 ((e (F.const_space m)).trans (u m).space.symm),
    fun m m' d f f' => j.eq_iff.1 (by rw [e (F.const_D m m' d f f'), Scaling.one_app, h.D (u m) (u m') f f' d])⟩, e, fun _ => u⟩

theorem generic {x : Q} (g : F.Generic x) : h.ground.Generic x := Ground.generic_iff.2 fun n U ψ X f c y => by
  choose T m u using fun i => h.up (f i).1
  simpa only [← Frame.Under.block u, Emb.excess_hom_eq] using
    g.excess_block_le m (fun i => (h.fits_iff (m i) (f i).1 (u i)).1 (f i).2) (X := j X) c y

end Under
end Surface
end SteinbergRankThree
