${
  rmexcompact.ss $e |- ( ph -> S C_ ( 0 [,] 1 ) ) $.
  rmexcompact.cl $e |- ( ph -> S e. ( Clsd ` ( topGen ` ran (,) ) ) ) $.
  $( A real closed set of readings lying in the unit interval is compact in
    the induced topology. $)
  rmexcompact $p |- ( ph -> ( ( topGen ` ran (,) ) |`t S ) e. Comp ) $=
    wph cioo crn ctg cfv cc0 c1 cicc co crest co cS crest co cioo crn ctg cfv
      cS crest co ccmp wph cioo crn ctg cfv ctop wcel cS cc0 c1 cicc co wss
      cc0 c1 cicc co cvv wcel cioo crn ctg cfv cc0 c1 cicc co crest co cS
      crest co cioo crn ctg cfv cS crest co wceq cioo crn ctg cfv ctop wcel
      wph retop a1i rmexcompact.ss wph cc0 c1 cicc ovexd cS cc0 c1 cicc co
      cioo crn ctg cfv ctop cvv restabs syl3anc wph cioo crn ctg cfv cc0 c1
      cicc co crest co ccmp wcel cS cioo crn ctg cfv cc0 c1 cicc co crest co
      ccld cfv wcel cioo crn ctg cfv cc0 c1 cicc co crest co cS crest co ccmp
      wcel wph cc0 cr wcel c1 cr wcel cioo crn ctg cfv cc0 c1 cicc co crest co
      ccmp wcel wph 0red wph 1red cc0 c1 cioo crn ctg cfv cc0 c1 cicc co crest
      co cioo crn ctg cfv cioo crn ctg cfv eqid cioo crn ctg cfv cc0 c1 cicc
      co crest co eqid icccmp syl2anc wph cc0 c1 cicc co cr wss cS cioo crn
      ctg cfv ccld cfv wcel cS cc0 c1 cicc co wss cS cioo crn ctg cfv cc0 c1
      cicc co crest co ccld cfv wcel wph cc0 c1 wph 0red wph 1red iccssred
      rmexcompact.cl rmexcompact.ss cc0 c1 cicc co cS cioo crn ctg cfv cr
      uniretop restcldi syl3anc cS cioo crn ctg cfv cc0 c1 cicc co crest co
      cmpcld syl2anc eqeltrrd $.
$}

${
  $d t S $.
  $d t ph $.
  rmexsup.ss $e |- ( ph -> S C_ ( 0 [,] 1 ) ) $.
  rmexsup.cl $e |- ( ph -> S e. ( Clsd ` ( topGen ` ran (,) ) ) ) $.
  rmexsup.ne $e |- ( ph -> S =/= (/) ) $.
  $( The supremum of a nonempty closed set of readings in the unit interval is
    attained. Apply the compact maximum theorem to the identity on that set.
    $)
  rmexsup $p |- ( ph -> sup ( S , RR , < ) e. S ) $=
    wph cid cS cres crn cr clt csup cS cr clt csup cS cid cS cres crn cr clt
      csup cS cr clt csup wceq wph cr cid cS cres crn cS clt cS rnresi supeq1i
      a1i wph cid cS cres crn cr clt csup cid cS cres crn cS wph cid cS cres
      crn cr clt csup cid cS cres crn wcel cid cS cres crn cr clt csup cr wcel
      vt cv cid cS cres cfv cid cS cres crn cr clt csup cle wbr vt cioo crn
      ctg cfv cS crest co cuni wral wph vt cioo crn ctg cfv cS crest co cuni
      cid cS cres cioo crn ctg cfv cS crest co cioo crn ctg cfv cioo crn ctg
      cfv cS crest co cuni eqid cioo crn ctg cfv eqid wph cS rmexsup.ss
      rmexsup.cl rmexcompact wph cioo crn ctg cfv cS crest co cioo crn ctg cfv
      cS crest co ccn co cioo crn ctg cfv cS crest co cioo crn ctg cfv ccn co
      cid cS cres wph cioo crn ctg cfv ctop wcel cioo crn ctg cfv cS crest co
      cioo crn ctg cfv cS crest co ccn co cioo crn ctg cfv cS crest co cioo
      crn ctg cfv ccn co wss cioo crn ctg cfv ctop wcel wph retop a1i cS cioo
      crn ctg cfv cS crest co cioo crn ctg cfv cnrest2r syl wph cioo crn ctg
      cfv cS crest co cS ctopon cfv wcel cid cS cres cioo crn ctg cfv cS crest
      co cioo crn ctg cfv cS crest co ccn co wcel wph cioo crn ctg cfv cr
      ctopon cfv wcel cS cr wss cioo crn ctg cfv cS crest co cS ctopon cfv
      wcel cioo crn ctg cfv cr ctopon cfv wcel wph retopon a1i wph cS cc0 c1
      cicc co cr rmexsup.ss wph cc0 c1 wph 0red wph 1red iccssred sstrd cS
      cioo crn ctg cfv cr resttopon syl2anc cioo crn ctg cfv cS crest co cS
      idcn syl sseldd wph cS cioo crn ctg cfv cS crest co cuni c0 wph cioo crn
      ctg cfv cS crest co cS ctopon cfv wcel cS cioo crn ctg cfv cS crest co
      cuni wceq wph cioo crn ctg cfv cr ctopon cfv wcel cS cr wss cioo crn ctg
      cfv cS crest co cS ctopon cfv wcel cioo crn ctg cfv cr ctopon cfv wcel
      wph retopon a1i wph cS cc0 c1 cicc co cr rmexsup.ss wph cc0 c1 wph 0red
      wph 1red iccssred sstrd cS cioo crn ctg cfv cr resttopon syl2anc cS cioo
      crn ctg cfv cS crest co toponuni syl rmexsup.ne eqnetrrd cncmpmax simp1d
      cS rnresi eleqtrdi eqeltrrd $.
$}

${
  $d f ph $.
  $d f C $.
  $d f M $.
  $d f g $.
  $d g ph $.
  $d g C $.
  $d g M $.
  rmexatt.eval $e |- ( ph -> M : C --> ( 0 [,] 1 ) ) $.
  rmexatt.cl $e |- ( ph -> ran M e. ( Clsd ` ( topGen ` ran (,) ) ) ) $.
  rmexatt.test $e |- ( ph -> H e. C ) $.
  $( Pull back the attained supremum along M to obtain a maximizing candidate.
    $)
  rmexatt $p |- ( ph -> E. f e. C A. g e. C ( M ` g ) <_ ( M ` f ) ) $=
    wph vf cv cM cfv cM crn cr clt csup wceq vg cv cM cfv vf cv cM cfv cle wbr
      vg cC wral vf cC wph vf cv cC wcel wa vf cv cM cfv cM crn cr clt csup
      wceq wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wph vf cv cC wcel wa vf
      cv cM cfv cM crn cr clt csup wceq wa vg cv cC wcel wa vg cv cM cfv cM
      crn cr clt csup vf cv cM cfv cle wph vf cv cC wcel wa vf cv cM cfv cM
      crn cr clt csup wceq wa vg cv cC wcel wa cM crn cc0 c1 vg cv cM cfv wph
      vf cv cC wcel wa vf cv cM cfv cM crn cr clt csup wceq wa vg cv cC wcel
      wa 0red wph vf cv cC wcel wa vf cv cM cfv cM crn cr clt csup wceq wa vg
      cv cC wcel wa 1red wph vf cv cC wcel wa vf cv cM cfv cM crn cr clt csup
      wceq wa cM crn cc0 c1 cicc co wss vg cv cC wcel wph cM crn cc0 c1 cicc
      co wss vf cv cC wcel vf cv cM cfv cM crn cr clt csup wceq wph cC cc0 c1
      cicc co cM rmexatt.eval frnd ad2antrr adantr wph vf cv cC wcel wa vf cv
      cM cfv cM crn cr clt csup wceq wa cM crn c0 wne vg cv cC wcel wph cM crn
      c0 wne vf cv cC wcel vf cv cM cfv cM crn cr clt csup wceq wph cM crn cH
      cM cfv wph cC cH cM wph cC cc0 c1 cicc co cM rmexatt.eval ffnd
      rmexatt.test fnfvelrnd ne0d ad2antrr adantr wph vf cv cC wcel wa vf cv
      cM cfv cM crn cr clt csup wceq wa vg cv cC wcel wa cC vg cv cM wph vf cv
      cC wcel wa vf cv cM cfv cM crn cr clt csup wceq wa cM cC wfn vg cv cC
      wcel wph cM cC wfn vf cv cC wcel vf cv cM cfv cM crn cr clt csup wceq
      wph cC cc0 c1 cicc co cM rmexatt.eval ffnd ad2antrr adantr wph vf cv cC
      wcel wa vf cv cM cfv cM crn cr clt csup wceq wa vg cv cC wcel simpr
      fnfvelrnd supiccub wph vf cv cC wcel wa vf cv cM cfv cM crn cr clt csup
      wceq wa vf cv cM cfv cM crn cr clt csup wceq vg cv cC wcel wph vf cv cC
      wcel wa vf cv cM cfv cM crn cr clt csup wceq simpr adantr breqtrrd
      ralrimiva wph cM crn cr clt csup cM crn wcel vf cv cM cfv cM crn cr clt
      csup wceq vf cC wrex wph cM crn wph cC cc0 c1 cicc co cM rmexatt.eval
      frnd rmexatt.cl wph cM crn cH cM cfv wph cC cH cM wph cC cc0 c1 cicc co
      cM rmexatt.eval ffnd rmexatt.test fnfvelrnd ne0d rmexsup wph cM cC wfn
      cM crn cr clt csup cM crn wcel vf cv cM cfv cM crn cr clt csup wceq vf
      cC wrex wb wph cC cc0 c1 cicc co cM rmexatt.eval ffnd vf cC cM crn cr
      clt csup cM fvelrnb syl mpbid reximddv3 $.
$}

${
  $d f ph $.
  $d f C $.
  $d f M $.
  $d f g $.
  $d g ph $.
  $d g C $.
  $d g M $.
  $d g H $.
  $d y ph $.
  $d y B $.
  $d y f $.
  $d y C $.
  $d y M $.
  $d y g $.
  rmexcl.eval $e |- ( ph -> M : C --> ( 0 [,] 1 ) ) $.
  rmexcl.cl $e |- ( ph -> ran M e. ( Clsd ` ( topGen ` ran (,) ) ) ) $.
  rmexcl.test $e |- ( ph -> H e. C ) $.
  rmexcl.pos $e |- ( ph -> 0 < ( M ` H ) ) $.
  rmexcl.inj $e |- ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) -> f : A -1-1-> B )
    $.
  rmexcl.step $e |- ( ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) /\ y e. ( B \
    ran f ) ) -> E. g e. C ( M ` f ) < ( M ` g ) ) $.
  $( Closed-range extremal principle. Only the scalar range must be closed.
    Neither a topology on the family nor an assumed maximizing map is needed.
    $)
  rmexcl $p |- ( ph -> E. f e. C ( f : A -1-1-onto-> B /\ 0 < ( M ` f ) ) ) $=
    wph vy cA cB cC vf vg cH cM wph cC cc0 c1 cicc co cr cM rmexcl.eval wph
      cc0 c1 wph 0red wph 1red iccssred fssd rmexcl.test rmexcl.pos wph cC vf
      vg cH cM rmexcl.eval rmexcl.cl rmexcl.test rmexatt rmexcl.inj
      rmexcl.step rmexmax $.
$}
