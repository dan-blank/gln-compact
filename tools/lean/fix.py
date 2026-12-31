# Our own changes to Lean's C++ (Apache 2.0, like Lean itself). Called by apply.sh, in the folder that holds src/.
# `fix.py 17534` settles the one conflict: keeps slot_stack of #17534, leaves out the functions of #16467, which is not in the set.
# `fix.py end`: #15493 needs maxVar and maxJp, which 4.34.1 does not hand over, so they are counted here, in C++; the C++ of #15928
# (applied only so that later changes fit) is taken out again, since it needs a part written in Lean.
import re,sys
p='src/library/ir_interpreter.cpp'; s=open(p).read()
def rep(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
if sys.argv[1]=='17534':
    m=re.search(r'<<<<<<< ours\n(.*?)=======\n(.*?)>>>>>>> theirs\n',s,re.S); t=m[2]
    s=s[:m.start()]+m[1]+t[t.index('// The IR manages reference counts'):]+s[m.end():]
    assert '<<<<<<<' not in s and 'g_non_native' not in s
else:
    # 4.34.1's DeclInfo has no maxVar, maxJp (#15493 adds them on the Lean side): counted here, once per entry of the symbol cache
    a=s.index('object_ref const & decl_info(decl const & b)'); b=s.index('\n',s.index('nat const & decl_max_var(decl const & b)'))
    s=s[:a]+'''struct frame_size { size_t m_var = 0; size_t m_jp = 0; bool m_known = false; };
static void add_frame_size(frame_size & r, array_ref<param> const & ps) {
    for (param const & p : ps) r.m_var = std::max(r.m_var, param_var(p).get_small_value());
}
static void add_frame_size(frame_size & r, fn_body const & b0) {
    fn_body const * b = &b0;
    while (true) {
        switch (fn_body_tag(*b)) {
        case fn_body_kind::VDecl: r.m_var = std::max(r.m_var, fn_body_vdecl_var(*b).get_small_value()); b = &fn_body_vdecl_cont(*b); break;
        case fn_body_kind::JDecl:
            r.m_jp = std::max(r.m_jp, fn_body_jdecl_id(*b).get_small_value() + 1);
            add_frame_size(r, fn_body_jdecl_params(*b)); add_frame_size(r, fn_body_jdecl_body(*b)); b = &fn_body_jdecl_cont(*b); break;
        case fn_body_kind::Set: b = &fn_body_set_cont(*b); break;
        case fn_body_kind::SetTag: b = &fn_body_set_tag_cont(*b); break;
        case fn_body_kind::USet: b = &fn_body_uset_cont(*b); break;
        case fn_body_kind::SSet: b = &fn_body_sset_cont(*b); break;
        case fn_body_kind::Inc: b = &fn_body_inc_cont(*b); break;
        case fn_body_kind::Dec: b = &fn_body_dec_cont(*b); break;
        case fn_body_kind::Del: b = &fn_body_del_cont(*b); break;
        case fn_body_kind::Case:
            for (alt_core const & a : fn_body_case_alts(*b))
                add_frame_size(r, alt_core_tag(a) == alt_core_kind::Ctor ? alt_core_ctor_cont(a) : alt_core_default_cont(a));
            return;
        case fn_body_kind::Ret: case fn_body_kind::Jmp: case fn_body_kind::Unreachable: return;
        }
    }
}
static void init_frame_size(frame_size & r, decl const & d) {
    add_frame_size(r, decl_params(d)); add_frame_size(r, decl_fun_body(d)); r.m_known = true;
}'''+s[b:]
    # the entry
    rep('        native_symbol_cache_entry m_native;\n    };','        native_symbol_cache_entry m_native;\n        mutable frame_size m_size = {};\n    };')
    rep('value eval_decl_body(decl const & d) {','value eval_decl_body(decl const & d, frame_size & z) {\n        if (!z.m_known) init_frame_size(z, d);')
    rep('decl_max_var(d).get_small_value()','z.m_var'); rep('decl_max_jp(d).get_small_value()','z.m_jp')
    rep('eval_decl_body(e.m_decl)','eval_decl_body(e.m_decl, e.m_size)',2)
    rep('object * r = eval_decl_body(d).m_obj;','symbol_cache_entry const & e = lookup_symbol(decl_fun_id(d));\n        frame_size z;\n        object * r = eval_decl_body(d, e.m_decl.raw() == d.raw() ? e.m_size : z).m_obj;')
    i=s.index('get_jp(jp_id const & j)'); t=s[i:i+300]; assert 'j.get_small_value() - 1' in t
    s=s[:i]+t.replace('j.get_small_value() - 1','j.get_small_value()').replace('// join points are 1-indexed','// slot 0 may stay empty')+s[i+300:]
    if '#include <algorithm>' not in s: s=s.replace('#include <string>','#include <algorithm>\n#include <string>',1)
    q='src/kernel/replace_fn.cpp'; k=open(q).read(); a=k.index('extern "C" object * lean_level_instantiate_params'); b=k.index('extern "C"',k.index('class instantiate_level_params_fn')); e=k.index('\n}\n',b)+3
    open(q,'w').write(k[:a]+k[e:])   # needs a Lean part (#15928)
open(p,'w').write(s)
