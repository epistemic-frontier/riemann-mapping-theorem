$( Package variant. Uses ~ ppf1fd from parallel-postulate. $)
${
  $d g C $.
  $d g F $.
  $d g M $.
  $d y ph $.
  $d y B $.
  $d y F $.
  rmext.inj $e |- ( ph -> F : A -1-1-> B ) $.
  rmext.mem $e |- ( ph -> F e. C ) $.
  rmext.eval $e |- ( ph -> M : C --> RR ) $.
  rmext.max $e |- ( ph -> A. g e. C ( M ` g ) <_ ( M ` F ) ) $.
  rmext.step $e |- ( ( ph /\ y e. ( B \ ran F ) ) -> E. g e. C ( M ` F ) < ( M
    ` g ) ) $.
  $( An extremal injection covers the target if every omitted point gives a
    competitor with strictly larger real value. The functional M can measure
    the derivative modulus at a fixed basepoint. $)
  rmext $p |- ( ph -> F : A -1-1-onto-> B ) $=
    wph cA cB cF wf1 cF crn cB wceq wa cA cB cF wf1o wph cA cB cF wf1 cF crn
      cB wceq rmext.inj wph cF crn cB wph cA cB cF wph cA cB cF rmext.inj ppf1fd frnd wph cB cF crn cdif c0 wceq cB cF crn
      wss wph vy cB cF crn cdif wph vy cv cB cF crn cdif wcel cF cM cfv vg cv
      cM cfv clt wbr vg cC wrex wph cF cM cfv vg cv cM cfv clt wbr wn vg cC
      wral cF cM cfv vg cv cM cfv clt wbr vg cC wrex wn wph vg cv cM cfv cF cM
      cfv cle wbr vg cC wral cF cM cfv vg cv cM cfv clt wbr wn vg cC wral
      rmext.max wph cC cr cM wf cF cC wcel wa vg cv cM cfv cF cM cfv cle wbr
      vg cC wral cF cM cfv vg cv cM cfv clt wbr wn vg cC wral wi wph cC cr cM
      wf cF cC wcel rmext.eval rmext.mem jca cC cr cM wf cF cC wcel wa vg cv
      cM cfv cF cM cfv cle wbr cF cM cfv vg cv cM cfv clt wbr wn vg cC cC cr
      cM wf cF cC wcel wa vg cv cC wcel wa vg cv cM cfv cF cM cfv cle wbr cF
      cM cfv vg cv cM cfv clt wbr wn cC cr cM wf cF cC wcel wa vg cv cC wcel
      wa vg cv cM cfv cF cM cfv cC cr cM wf cF cC wcel wa vg cv cC wcel wa cC
      cr vg cv cM cC cr cM wf cF cC wcel vg cv cC wcel simpll cC cr cM wf cF
      cC wcel wa vg cv cC wcel simpr ffvelcdmd cC cr cM wf cF cC wcel wa vg cv
      cC wcel wa cC cr cF cM cC cr cM wf cF cC wcel vg cv cC wcel simpll cC cr
      cM wf cF cC wcel vg cv cC wcel simplr ffvelcdmd lenltd biimpd ralimdva
      syl mpd cF cM cfv vg cv cM cfv clt wbr vg cC ralnex sylib wph vy cv cB
      cF crn cdif wcel cF cM cfv vg cv cM cfv clt wbr vg cC wrex rmext.step ex
      mtod eq0rdv cB cF crn ssdif0 sylibr eqssd jca cA cB cF dff1o5 sylibr $.
$}

${
  $d f ph $.
  $d f C $.
  $d f M $.
  $d f g $.
  $d g C $.
  $d g M $.
  $d g H $.
  $d y ph $.
  $d y B $.
  $d y f $.
  $d y C $.
  $d y M $.
  $d y g $.
  rmexmax.eval $e |- ( ph -> M : C --> RR ) $.
  rmexmax.mem $e |- ( ph -> H e. C ) $.
  rmexmax.pos $e |- ( ph -> 0 < ( M ` H ) ) $.
  rmexmax.att $e |- ( ph -> E. f e. C A. g e. C ( M ` g ) <_ ( M ` f ) ) $.
  rmexmax.inj $e |- ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) -> f : A -1-1-> B
    ) $.
  rmexmax.step $e |- ( ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) /\ y e. ( B \
    ran f ) ) -> E. g e. C ( M ` f ) < ( M ` g ) ) $.
  $( A positive test value prevents a maximizing map from degenerating. Only
    the positive part of C must consist of injections and admit strict
    improvement at omitted points. $)
  rmexmax $p |- ( ph -> E. f e. C ( f : A -1-1-onto-> B /\ 0 < ( M ` f ) ) )
    $=
    wph vg cv cM cfv vf cv cM cfv cle wbr vg cC wral cA cB vf cv wf1o cc0 vf
      cv cM cfv clt wbr wa vf cC wph vf cv cC wcel wa vg cv cM cfv vf cv cM
      cfv cle wbr vg cC wral wa cA cB vf cv wf1o cc0 vf cv cM cfv clt wbr wph
      vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wral wa vy cA
      cB cC vg vf cv cM wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr
      vg cC wral wa wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wa cA cB vf
      cv wf1 wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wral
      wa wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wph vf cv cC wcel wa vg
      cv cM cfv vf cv cM cfv cle wbr vg cC wral simpl wph vf cv cC wcel wa vg
      cv cM cfv vf cv cM cfv cle wbr vg cC wral wa cc0 cH cM cfv vf cv cM cfv
      wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wral wa
      0red wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wral
      wa cC cr cH cM wph cC cr cM wf vf cv cC wcel vg cv cM cfv vf cv cM cfv
      cle wbr vg cC wral rmexmax.eval ad2antrr wph cH cC wcel vf cv cC wcel vg
      cv cM cfv vf cv cM cfv cle wbr vg cC wral rmexmax.mem ad2antrr ffvelcdmd
      wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wral wa cC
      cr vf cv cM wph cC cr cM wf vf cv cC wcel vg cv cM cfv vf cv cM cfv cle
      wbr vg cC wral rmexmax.eval ad2antrr wph vf cv cC wcel vg cv cM cfv vf
      cv cM cfv cle wbr vg cC wral simplr ffvelcdmd wph cc0 cH cM cfv clt wbr
      vf cv cC wcel vg cv cM cfv vf cv cM cfv cle wbr vg cC wral rmexmax.pos
      ad2antrr wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC
      wral wa vg cv cM cfv vf cv cM cfv cle wbr cH cM cfv vf cv cM cfv cle wbr
      vg cC cH vg cv cH wceq vg cv cM cfv cH cM cfv vf cv cM cfv cle vg cv cH
      cM fveq2 breq1d wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr
      vg cC wral simpr wph cH cC wcel vf cv cC wcel vg cv cM cfv vf cv cM cfv
      cle wbr vg cC wral rmexmax.mem ad2antrr rspcdva ltletrd jca rmexmax.inj
      syl wph vf cv cC wcel vg cv cM cfv vf cv cM cfv cle wbr vg cC wral
      simplr wph cC cr cM wf vf cv cC wcel vg cv cM cfv vf cv cM cfv cle wbr
      vg cC wral rmexmax.eval ad2antrr wph vf cv cC wcel wa vg cv cM cfv vf cv
      cM cfv cle wbr vg cC wral simpr wph vf cv cC wcel wa vg cv cM cfv vf cv
      cM cfv cle wbr vg cC wral wa wph vf cv cC wcel wa cc0 vf cv cM cfv clt
      wbr wa vy cv cB vf cv crn cdif wcel vf cv cM cfv vg cv cM cfv clt wbr vg
      cC wrex wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC
      wral wa wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wph vf cv cC wcel
      wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wral simpl wph vf cv cC wcel
      wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wral wa cc0 cH cM cfv vf cv
      cM cfv wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wral
      wa 0red wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC
      wral wa cC cr cH cM wph cC cr cM wf vf cv cC wcel vg cv cM cfv vf cv cM
      cfv cle wbr vg cC wral rmexmax.eval ad2antrr wph cH cC wcel vf cv cC
      wcel vg cv cM cfv vf cv cM cfv cle wbr vg cC wral rmexmax.mem ad2antrr
      ffvelcdmd wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC
      wral wa cC cr vf cv cM wph cC cr cM wf vf cv cC wcel vg cv cM cfv vf cv
      cM cfv cle wbr vg cC wral rmexmax.eval ad2antrr wph vf cv cC wcel vg cv
      cM cfv vf cv cM cfv cle wbr vg cC wral simplr ffvelcdmd wph cc0 cH cM
      cfv clt wbr vf cv cC wcel vg cv cM cfv vf cv cM cfv cle wbr vg cC wral
      rmexmax.pos ad2antrr wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle
      wbr vg cC wral wa vg cv cM cfv vf cv cM cfv cle wbr cH cM cfv vf cv cM
      cfv cle wbr vg cC cH vg cv cH wceq vg cv cM cfv cH cM cfv vf cv cM cfv
      cle vg cv cH cM fveq2 breq1d wph vf cv cC wcel wa vg cv cM cfv vf cv cM
      cfv cle wbr vg cC wral simpr wph cH cC wcel vf cv cC wcel vg cv cM cfv
      vf cv cM cfv cle wbr vg cC wral rmexmax.mem ad2antrr rspcdva ltletrd jca
      rmexmax.step sylan rmext wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv
      cle wbr vg cC wral wa cc0 cH cM cfv vf cv cM cfv wph vf cv cC wcel wa vg
      cv cM cfv vf cv cM cfv cle wbr vg cC wral wa 0red wph vf cv cC wcel wa
      vg cv cM cfv vf cv cM cfv cle wbr vg cC wral wa cC cr cH cM wph cC cr cM
      wf vf cv cC wcel vg cv cM cfv vf cv cM cfv cle wbr vg cC wral
      rmexmax.eval ad2antrr wph cH cC wcel vf cv cC wcel vg cv cM cfv vf cv cM
      cfv cle wbr vg cC wral rmexmax.mem ad2antrr ffvelcdmd wph vf cv cC wcel
      wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wral wa cC cr vf cv cM wph cC
      cr cM wf vf cv cC wcel vg cv cM cfv vf cv cM cfv cle wbr vg cC wral
      rmexmax.eval ad2antrr wph vf cv cC wcel vg cv cM cfv vf cv cM cfv cle
      wbr vg cC wral simplr ffvelcdmd wph cc0 cH cM cfv clt wbr vf cv cC wcel
      vg cv cM cfv vf cv cM cfv cle wbr vg cC wral rmexmax.pos ad2antrr wph vf
      cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wral wa vg cv cM
      cfv vf cv cM cfv cle wbr cH cM cfv vf cv cM cfv cle wbr vg cC cH vg cv
      cH wceq vg cv cM cfv cH cM cfv vf cv cM cfv cle vg cv cH cM fveq2 breq1d
      wph vf cv cC wcel wa vg cv cM cfv vf cv cM cfv cle wbr vg cC wral simpr
      wph cH cC wcel vf cv cC wcel vg cv cM cfv vf cv cM cfv cle wbr vg cC
      wral rmexmax.mem ad2antrr rspcdva ltletrd jca rmexmax.att reximddv3 $.
$}

${
  $d f ph $.
  $d f C $.
  $d f M $.
  $d f g $.
  $d g C $.
  $d g M $.
  $d g H $.
  $d y ph $.
  $d y B $.
  $d y f $.
  $d y C $.
  $d y M $.
  $d y g $.
  $d f J $.
  $d f ph $.
  $d g J $.
  $d g ph $.
  rmexcmp.set $e |- C = U. J $.
  rmexcmp.cmp $e |- ( ph -> J e. Comp ) $.
  rmexcmp.cn $e |- ( ph -> M e. ( J Cn ( topGen ` ran (,) ) ) ) $.
  rmexcmp.mem $e |- ( ph -> H e. C ) $.
  rmexcmp.pos $e |- ( ph -> 0 < ( M ` H ) ) $.
  rmexcmp.inj $e |- ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) -> f : A -1-1-> B
    ) $.
  rmexcmp.step $e |- ( ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) /\ y e. ( B \
    ran f ) ) -> E. g e. C ( M ` f ) < ( M ` g ) ) $.
  $( Compact-family extremal principle. The extreme value theorem supplies
    attainment. The family may contain maps of zero value, for instance the
    constant zero map in a normal-family compactification. $)
  rmexcmp $p |- ( ph -> E. f e. C ( f : A -1-1-onto-> B /\ 0 < ( M ` f ) ) )
    $=
    wph vy cA cB cC vf vg cH cM wph cM cJ cioo crn ctg cfv ccn co wcel cC cr
      cM wf rmexcmp.cn cM cJ cioo crn ctg cfv cC cr rmexcmp.set uniretop cnf
      syl rmexcmp.mem rmexcmp.pos wph vf vg cM cJ cioo crn ctg cfv cC
      rmexcmp.set cioo crn ctg cfv eqid rmexcmp.cmp rmexcmp.cn wph cC cH
      rmexcmp.mem ne0d evth rmexcmp.inj rmexcmp.step rmexmax $.
$}
