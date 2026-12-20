${
  rmanopss.a $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  $( A complex open set lies in the complex plane. $)
  rmanopss $p |- ( ph -> A C_ CC ) $=
    wph cA ccnfld ctopn cfv cuni cc wph cA ccnfld ctopn cfv wcel cA ccnfld
      ctopn cfv cuni wss rmanopss.a cA ccnfld ctopn cfv elssuni syl unicntop
      sseqtrrdi $.
  rmanpre.f $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmanpre.b $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  $( The preimage of a complex open set under a continuous function on an open
    set is open. $)
  rmanpre $p |- ( ph -> ( `' F " B ) e. ( TopOpen ` CCfld ) ) $=
    wph cF ccnv cB cima ccnfld ctopn cfv wcel cF ccnv cB cima cA wss wph cF
      ccnv cB cima ccnfld ctopn cfv cA crest co wcel cF ccnv cB cima ccnfld
      ctopn cfv wcel cF ccnv cB cima cA wss wa wph cF ccnfld ctopn cfv cA
      crest co ccnfld ctopn cfv cc crest co ccn co wcel cB ccnfld ctopn cfv cc
      crest co wcel cF ccnv cB cima ccnfld ctopn cfv cA crest co wcel wph cF
      cA cc ccncf co ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cc crest co
      ccn co rmanpre.f wph cA cc wss cc cc wss cA cc ccncf co ccnfld ctopn cfv
      cA crest co ccnfld ctopn cfv cc crest co ccn co wceq wph cA rmanopss.a
      rmanopss cc cc wss wph cc ssid a1i cA cc ccnfld ctopn cfv ccnfld ctopn
      cfv cA crest co ccnfld ctopn cfv cc crest co ccnfld ctopn cfv eqid
      ccnfld ctopn cfv cA crest co eqid ccnfld ctopn cfv cc crest co eqid
      cncfcn syl2anc eleqtrd wph cB ccnfld ctopn cfv ccnfld ctopn cfv cc crest
      co rmanpre.b rmfsx033 eleqtrrdi cB cF ccnfld ctopn cfv cA crest co
      ccnfld ctopn cfv cc crest co cnima syl2anc wph ccnfld ctopn cfv ctop
      wcel cA ccnfld ctopn cfv wcel cF ccnv cB cima ccnfld ctopn cfv cA crest
      co wcel cF ccnv cB cima ccnfld ctopn cfv wcel cF ccnv cB cima cA wss wa
      wb ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop rmanopss.a cA cF ccnv
      cB cima ccnfld ctopn cfv restopn2 sylancr mpbid simpld $.
$}

${
  $d u P $.
  $d u ph $.
  rmanpol.p $e |- ( ph -> P e. CC ) $.
  $( The polynomial sending a root value to its source point is continuous. $)
  rmanpol $p |- ( ph -> ( u e. CC |-> ( P + ( u ^ 2 ) ) ) e. ( CC -cn-> CC ) )
    $=
    wph vu cP vu cv c2 cexp co cc wph cP cc wcel vu cc cP cmpt cc cc ccncf co
      wcel rmanpol.p vu cP vu cc cP cmpt vu cc cP cmpt eqid constcncf syl vu
      cc vu cv c2 cexp co cmpt cc cc ccncf co wcel wph c2 cn0 wcel vu cc vu cv
      c2 cexp co cmpt cc cc ccncf co wcel 2nn0 vu c2 expcncf ax-mp a1i addcncf
      $.
  rmanpol.a $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  $( The full preimage of the source under the shifted square map is open. $)
  rmanpolop $p |- ( ph -> ( `' ( u e. CC |-> ( P + ( u ^ 2 ) ) ) " A ) e. (
    TopOpen ` CCfld ) ) $=
    wph cc cA vu cc cP vu cv c2 cexp co caddc co cmpt cc ccnfld ctopn cfv wcel
      wph ccnfld ctopn cfv ctop wcel cc ccnfld ctopn cfv wcel ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv cc unicntop topopn ax-mp
      a1i wph vu cP rmanpol.p rmanpol rmanpol.a rmanpre $.
$}
${
  rmrg238.1 $e |- ( ph -> A : B --> D ) $.
  $( Shared derivation using syl, ffnd, elpreima. $)
  rmrg238 $p |- ( ph -> ( C e. ( `' A " .|| ) <-> ( C e. B /\ ( A ` C ) e. .||
    ) ) ) $=
    wph cA cB wfn cC cA ccnv c.pa cima wcel cC cB wcel cC cA cfv c.pa wcel wa
      wb wph cB cD cA rmrg238.1 ffnd cB cC c.pa cA elpreima syl $.
$}

${
  rmwt347.1 $e |- ( ph -> A e. ( B -cn-> CC ) ) $.
  rmwt347.2 $e |- ( A e. ( B -cn-> CC ) -> A : B --> CC ) $.
  $( Shared derivation using syl, ffnd, syl, elpreima. $)
  rmwt347 $p |- ( ph -> ( C e. ( `' A " .|| ) <-> ( C e. B /\ ( A ` C ) e. .||
    ) ) ) $=
    wph cA cB cC c.pa cc wph cA cB cc ccncf co wcel cB cc cA wf rmwt347.1
      rmwt347.2 syl rmrg238 $.
$}

${
  rmws363.1 $e |- ( ph -> th ) $.
  rmws363.2 $e |- ( ph -> ( th <-> ( ps /\ ch ) ) ) $.
  $( Shared derivation using simprd, mpbid. $)
  rmws363 $p |- ( ph -> ch ) $=
    wph wps wch wph wth wps wch wa rmws363.1 rmws363.2 mpbid simprd $.
$}

${
  $d .|| x $.
  $d A x $.
  $d C x $.
  rmctrl208.1 $e |- ( x = A -> B = C ) $.
  rmctrl208.2 $e |- ( ph -> A e. .|| ) $.
  rmctrl208.3 $e |- ( ph -> C e. D ) $.
  $( Shared derivation using fvmptd3, eqid. $)
  rmctrl208 $p |- ( ph -> ( ( x e. .|| |-> B ) ` A ) = C ) $=
    wph vx cA cB cC c.pa vx c.pa cB cmpt cD vx c.pa cB cmpt eqid rmctrl208.1
      rmctrl208.2 rmctrl208.3 fvmptd3 $.
$}


${
  $d u P $.
  $d u X $.
  rmanpoly.p $e |- ( ph -> P e. CC ) $.
  rmanpoly.x $e |- ( ph -> X e. ( `' ( u e. CC |-> ( P + ( u ^ 2 ) ) ) " A ) )
    $.
  $( Membership in this preimage implies complex-valuedness. $)
  rmanpyc $p |- ( ph -> X e. CC ) $=
    wph cX cc wcel cX vu cc cP vu cv c2 cexp co caddc co cmpt cfv cA wcel wph
      cX vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima wcel cX cc wcel
      cX vu cc cP vu cv c2 cexp co caddc co cmpt cfv cA wcel wa rmanpoly.x wph
      vu cc cP vu cv c2 cexp co caddc co cmpt cc cX cA wph cP cc wcel vu cc cP
      vu cv c2 cexp co caddc co cmpt cc cc ccncf co wcel rmanpoly.p cP cc wcel
      vu cP cP cc wcel id rmanpol syl cc cc vu cc cP vu cv c2 cexp co caddc co
      cmpt cncff rmwt347 mpbid simpld $.
  $( The shifted square of a point of the preimage belongs to the source. $)
  rmanpya $p |- ( ph -> ( P + ( X ^ 2 ) ) e. A ) $=
    wph cX vu cc cP vu cv c2 cexp co caddc co cmpt cfv cP cX c2 cexp co caddc
      co cA wph vu cX cP vu cv c2 cexp co caddc co cP cX c2 cexp co caddc co
      cc cc vu cv cX wceq vu cv c2 cexp co cX c2 cexp co cP caddc vu cv cX c2
      cexp oveq1 oveq2d wph cX cc wcel cX vu cc cP vu cv c2 cexp co caddc co
      cmpt cfv cA wcel wph cX vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA
      cima wcel cX cc wcel cX vu cc cP vu cv c2 cexp co caddc co cmpt cfv cA
      wcel wa rmanpoly.x wph vu cc cP vu cv c2 cexp co caddc co cmpt cc cX cA
      wph cP cc wcel vu cc cP vu cv c2 cexp co caddc co cmpt cc cc ccncf co
      wcel rmanpoly.p cP cc wcel vu cP cP cc wcel id rmanpol syl cc cc vu cc
      cP vu cv c2 cexp co caddc co cmpt cncff rmwt347 mpbid simpld wph cP cX
      c2 cexp co rmanpoly.p wph cX wph cX cc wcel cX vu cc cP vu cv c2 cexp co
      caddc co cmpt cfv cA wcel wph cX vu cc cP vu cv c2 cexp co caddc co cmpt
      ccnv cA cima wcel cX cc wcel cX vu cc cP vu cv c2 cexp co caddc co cmpt
      cfv cA wcel wa rmanpoly.x wph vu cc cP vu cv c2 cexp co caddc co cmpt cc
      cX cA wph cP cc wcel vu cc cP vu cv c2 cexp co caddc co cmpt cc cc ccncf
      co wcel rmanpoly.p cP cc wcel vu cP cP cc wcel id rmanpol syl cc cc vu
      cc cP vu cv c2 cexp co caddc co cmpt cncff rmwt347 mpbid simpld sqcld
      addcld rmctrl208 wph cX cc wcel cX vu cc cP vu cv c2 cexp co caddc co
      cmpt cfv cA wcel cX vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima
      wcel rmanpoly.x wph vu cc cP vu cv c2 cexp co caddc co cmpt cc cX cA wph
      cP cc wcel vu cc cP vu cv c2 cexp co caddc co cmpt cc cc ccncf co wcel
      rmanpoly.p cP cc wcel vu cP cP cc wcel id rmanpol syl cc cc vu cc cP vu
      cv c2 cexp co caddc co cmpt cncff rmwt347 rmws363 eqeltrrd $.
$}

${
  $d u P $.
  $d u X $.
  rmanpin.1 $e |- ( ph -> P e. CC ) $.
  rmanpin.2 $e |- ( ph -> X e. CC ) $.
  rmanpin.3 $e |- ( ph -> ( P + ( X ^ 2 ) ) e. A ) $.
  $( An introduction rule for the shifted square preimage. $)
  rmanpin $p |- ( ph -> X e. ( `' ( u e. CC |-> ( P + ( u ^ 2 ) ) ) " A ) ) $=
    wph cX vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima wcel cX cc
      wcel cX vu cc cP vu cv c2 cexp co caddc co cmpt cfv cA wcel rmanpin.2
      wph cX vu cc cP vu cv c2 cexp co caddc co cmpt cfv cP cX c2 cexp co
      caddc co cA wph vu cX cP vu cv c2 cexp co caddc co cP cX c2 cexp co
      caddc co cc cc vu cv cX wceq vu cv c2 cexp co cX c2 cexp co cP caddc vu
      cv cX c2 cexp oveq1 oveq2d rmanpin.2 wph cP cX c2 cexp co rmanpin.1 wph
      cX rmanpin.2 sqcld addcld rmctrl208 rmanpin.3 eqeltrd wph vu cc cP vu cv
      c2 cexp co caddc co cmpt cc cX cA wph cP cc wcel vu cc cP vu cv c2 cexp
      co caddc co cmpt cc cc ccncf co wcel rmanpin.1 cP cc wcel vu cP cP cc
      wcel id rmanpol syl cc cc vu cc cP vu cv c2 cexp co caddc co cmpt cncff
      rmwt347 mpbir2and $.
$}

${
  $d u y $.
  $d u ph $.
  $d u A $.
  $d u P $.
  $d u H $.
  $d y A $.
  $d y P $.
  $d y H $.
  $d y ph $.
  rmanhsum.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanhsum.2 $e |- ( ph -> P e. CC ) $.
  rmanhsum.3 $e |- ( ph -> H e. ( A -cn-> CC ) ) $.
  $( On the full preimage the sum of the chosen root at the shifted square and
    the argument is continuous. $)
  rmanhsum $p |- ( ph -> ( y e. ( `' ( u e. CC |-> ( P + ( u ^ 2 ) ) ) " A )
    |-> ( ( H ` ( P + ( y ^ 2 ) ) ) + y ) ) e. ( ( `' ( u e. CC |-> ( P + ( u
    ^ 2 ) ) ) " A ) -cn-> CC ) ) $=
    wph vy cP vy cv c2 cexp co caddc co cH cfv vy cv vu cc cP vu cv c2 cexp co
      caddc co cmpt ccnv cA cima wph vy vu cc cP vu cv c2 cexp co caddc co
      cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cA cc cH wph vy cc cc vu
      cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cA cP vy cv c2 cexp co
      caddc co vy cc cP vy cv c2 cexp co caddc co cmpt vy cc cP vy cv c2 cexp
      co caddc co cmpt eqid wph vy cP rmanhsum.2 rmanpol wph vu cc cP vu cv c2
      cexp co caddc co cmpt ccnv cA cima wph vu cA cP rmanhsum.2 rmanhsum.1
      rmanpolop rmanopss wph cA rmanhsum.1 rmanopss wph vy cv vu cc cP vu cv
      c2 cexp co caddc co cmpt ccnv cA cima wcel wa vu cA cP vy cv wph cP cc
      wcel vy cv vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima wcel
      rmanhsum.2 adantr wph vy cv vu cc cP vu cv c2 cexp co caddc co cmpt ccnv
      cA cima wcel simpr rmanpya cncfmptssg rmanhsum.3 cncfcompt wph vy vu cc
      cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cc wph vu cc cP vu cv c2
      cexp co caddc co cmpt ccnv cA cima wph vu cA cP rmanhsum.2 rmanhsum.1
      rmanpolop rmanopss cc cc wss wph cc ssid a1i idcncfg addcncf $.
  $( The nonvanishing locus of the sum is open. It will select exactly the
    chosen sheet. $)
  rmanhsop $p |- ( ph -> ( `' ( y e. ( `' ( u e. CC |-> ( P + ( u ^ 2 ) ) ) "
    A ) |-> ( ( H ` ( P + ( y ^ 2 ) ) ) + y ) ) " ( CC \ { 0 } ) ) e. (
    TopOpen ` CCfld ) ) $=
    wph vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cc cc0 csn cdif
      vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp
      co caddc co cH cfv vy cv caddc co cmpt wph vu cA cP rmanhsum.2
      rmanhsum.1 rmanpolop wph vy vu cA cP cH rmanhsum.1 rmanhsum.2 rmanhsum.3
      rmanhsum cc cc0 csn cdif ccnfld ctopn cfv wcel wph cnn0opn a1i rmanpre
      $.
$}
${
  rmut148.1 $e |- ( ph -> A e. ( B -cn-> C ) ) $.
  $( Shared derivation using syl, cncff. $)
  rmut148 $p |- ( ph -> A : B --> C ) $=
    wph cA cB cC ccncf co wcel cB cC cA wf rmut148.1 cB cC cA cncff syl $.
$}

${
  $d A x $.
  $d A y $.
  $d B x $.
  $d B y $.
  $d C x $.
  $d C y $.
  $d x y $.
  rmctrl113.1 $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  rmctrl113.2 $e |- ( ph -> A e. CC ) $.
  rmctrl113.3 $e |- ( ph -> C e. ( B -cn-> CC ) ) $.
  $( Shared derivation using rmwt347, syl3anc, rmanhsum, simp1d, id. $)
  rmctrl113 $p |- ( ph -> ( .|| e. ( `' ( x e. ( `' ( y e. CC |-> ( A + ( y ^
    2 ) ) ) " B ) |-> ( ( C ` ( A + ( x ^ 2 ) ) ) + x ) ) " ( CC \ { 0 } ) )
    <-> ( .|| e. ( `' ( y e. CC |-> ( A + ( y ^ 2 ) ) ) " B ) /\ ( ( x e. ( `'
    ( y e. CC |-> ( A + ( y ^ 2 ) ) ) " B ) |-> ( ( C ` ( A + ( x ^ 2 ) ) ) +
    x ) ) ` .|| ) e. ( CC \ { 0 } ) ) ) ) $=
    wph vx vy cc cA vy cv c2 cexp co caddc co cmpt ccnv cB cima cA vx cv c2
      cexp co caddc co cC cfv vx cv caddc co cmpt vy cc cA vy cv c2 cexp co
      caddc co cmpt ccnv cB cima c.pa cc cc0 csn cdif wph cB ccnfld ctopn cfv
      wcel cA cc wcel cC cB cc ccncf co wcel vx vy cc cA vy cv c2 cexp co
      caddc co cmpt ccnv cB cima cA vx cv c2 cexp co caddc co cC cfv vx cv
      caddc co cmpt vy cc cA vy cv c2 cexp co caddc co cmpt ccnv cB cima cc
      ccncf co wcel rmctrl113.1 rmctrl113.2 rmctrl113.3 cB ccnfld ctopn cfv
      wcel cA cc wcel cC cB cc ccncf co wcel w3a vx vy cB cA cC cB ccnfld
      ctopn cfv wcel cA cc wcel cC cB cc ccncf co wcel w3a cB ccnfld ctopn cfv
      wcel cA cc wcel cC cB cc ccncf co wcel cB ccnfld ctopn cfv wcel cA cc
      wcel cC cB cc ccncf co wcel w3a id simp1d cB ccnfld ctopn cfv wcel cA cc
      wcel cC cB cc ccncf co wcel w3a cB ccnfld ctopn cfv wcel cA cc wcel cC
      cB cc ccncf co wcel cB ccnfld ctopn cfv wcel cA cc wcel cC cB cc ccncf
      co wcel w3a id simp2d cB ccnfld ctopn cfv wcel cA cc wcel cC cB cc ccncf
      co wcel w3a cB ccnfld ctopn cfv wcel cA cc wcel cC cB cc ccncf co wcel
      cB ccnfld ctopn cfv wcel cA cc wcel cC cB cc ccncf co wcel w3a id simp3d
      rmanhsum syl3anc vy cc cA vy cv c2 cexp co caddc co cmpt ccnv cB cima cc
      vx vy cc cA vy cv c2 cexp co caddc co cmpt ccnv cB cima cA vx cv c2 cexp
      co caddc co cC cfv vx cv caddc co cmpt cncff rmwt347 $.
$}


${
  $d u y $.
  $d u A $.
  $d u P $.
  $d u H $.
  $d y A $.
  $d y P $.
  $d y H $.
  $d u X $.
  $d y X $.
  rmanhsval.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanhsval.2 $e |- ( ph -> P e. CC ) $.
  rmanhsval.3 $e |- ( ph -> H e. ( A -cn-> CC ) ) $.
  rmanhsval.x $e |- ( ph -> X e. ( `' ( u e. CC |-> ( P + ( u ^ 2 ) ) ) " A )
    ) $.
  $( Evaluation of the continuous branch selector. $)
  rmanhsval $p |- ( ph -> ( ( y e. ( `' ( u e. CC |-> ( P + ( u ^ 2 ) ) ) " A
    ) |-> ( ( H ` ( P + ( y ^ 2 ) ) ) + y ) ) ` X ) = ( ( H ` ( P + ( X ^ 2 )
    ) ) + X ) ) $=
    wph vy cX cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cP cX c2 cexp
      co caddc co cH cfv cX caddc co vu cc cP vu cv c2 cexp co caddc co cmpt
      ccnv cA cima cc vy cv cX wceq cP vy cv c2 cexp co caddc co cH cfv cP cX
      c2 cexp co caddc co cH cfv vy cv cX caddc vy cv cX wceq cP vy cv c2 cexp
      co caddc co cP cX c2 cexp co caddc co cH vy cv cX wceq vy cv c2 cexp co
      cX c2 cexp co cP caddc vy cv cX c2 cexp oveq1 oveq2d fveq2d vy cv cX
      wceq id oveq12d rmanhsval.x wph cP cX c2 cexp co caddc co cH cfv cX wph
      cA cc cP cX c2 cexp co caddc co cH wph cH cA cc rmanhsval.3 rmut148 wph
      vu cA cP cX rmanhsval.2 rmanhsval.x rmanpya ffvelcdmd wph vu cA cP cX
      rmanhsval.2 rmanhsval.x rmanpyc addcld rmctrl208 $.
  rmanhsval.n $e |- ( ph -> ( ( H ` ( P + ( X ^ 2 ) ) ) + X ) =/= 0 ) $.
  $( A nonzero sum puts a point of the preimage in the selected open set. $)
  rmanhsin $p |- ( ph -> X e. ( `' ( y e. ( `' ( u e. CC |-> ( P + ( u ^ 2 ) )
    ) " A ) |-> ( ( H ` ( P + ( y ^ 2 ) ) ) + y ) ) " ( CC \ { 0 } ) ) ) $=
    wph cX vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2
      cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima
      wcel cX vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima wcel cX vy
      vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co
      caddc co cH cfv vy cv caddc co cmpt cfv cc cc0 csn cdif wcel rmanhsval.x
      wph cX vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv
      c2 cexp co caddc co cH cfv vy cv caddc co cmpt cfv cP cX c2 cexp co
      caddc co cH cfv cX caddc co cc cc0 csn cdif wph vy vu cA cP cH cX
      rmanhsval.1 rmanhsval.2 rmanhsval.3 rmanhsval.x rmanhsval wph cP cX c2
      cexp co caddc co cH cfv cX caddc co cc cc0 wph cP cX c2 cexp co caddc co
      cH cfv cX wph cA cc cP cX c2 cexp co caddc co cH wph cH cA cc
      rmanhsval.3 rmut148 wph vu cA cP cX rmanhsval.2 rmanhsval.x rmanpya
      ffvelcdmd wph vu cA cP cX rmanhsval.2 rmanhsval.x rmanpyc addcld
      rmanhsval.n eldifsnd eqeltrd wph vy vu cP cA cH cX rmanhsval.1
      rmanhsval.2 rmanhsval.3 rmctrl113 mpbir2and $.
$}
${
  rmfsx066.1 $e |- ( ph -> th ) $.
  rmfsx066.2 $e |- ( th <-> ( ps /\ ch ) ) $.
  $( Shared derivation using simprd, sylib. $)
  rmfsx066 $p |- ( ph -> ch ) $=
    wph wps wch wph wth wps wch wa rmfsx066.1 rmfsx066.2 sylib simprd $.
$}


${
  $d u y $.
  $d u A $.
  $d u P $.
  $d u H $.
  $d y A $.
  $d y P $.
  $d y H $.
  $d u X $.
  $d y X $.
  rmanhsx.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanhsx.2 $e |- ( ph -> P e. CC ) $.
  rmanhsx.3 $e |- ( ph -> H e. ( A -cn-> CC ) ) $.
  rmanhsx.4 $e |- ( ph -> X e. ( `' ( y e. ( `' ( u e. CC |-> ( P + ( u ^ 2 )
    ) ) " A ) |-> ( ( H ` ( P + ( y ^ 2 ) ) ) + y ) ) " ( CC \ { 0 } ) ) ) $.
  $( The selected open set is contained in the full preimage. $)
  rmanhsx $p |- ( ph -> X e. ( `' ( u e. CC |-> ( P + ( u ^ 2 ) ) ) " A ) ) $=
    wph cX vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima wcel cX vy vu
      cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co
      caddc co cH cfv vy cv caddc co cmpt cfv cc cc0 csn cdif wcel wph cX vy
      vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co
      caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel cX vu
      cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima wcel cX vy vu cc cP vu
      cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH
      cfv vy cv caddc co cmpt cfv cc cc0 csn cdif wcel wa rmanhsx.4 wph vy vu
      cP cA cH cX rmanhsx.1 rmanhsx.2 rmanhsx.3 rmctrl113 mpbid simpld $.
  $( The sum is nonzero at each point of the selected open set. $)
  rmanhsne $p |- ( ph -> ( ( H ` ( P + ( X ^ 2 ) ) ) + X ) =/= 0 ) $=
    wph cP cX c2 cexp co caddc co cH cfv cX caddc co cc wcel cP cX c2 cexp co
      caddc co cH cfv cX caddc co cc0 wne cP cX c2 cexp co caddc co cH cfv cX
      caddc co cc cc0 csn cdif wcel wph cX vy vu cc cP vu cv c2 cexp co caddc
      co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co
      cmpt cfv cP cX c2 cexp co caddc co cH cfv cX caddc co cc cc0 csn cdif
      wph vy vu cA cP cH cX rmanhsx.1 rmanhsx.2 rmanhsx.3 wph vy vu cA cP cH
      cX rmanhsx.1 rmanhsx.2 rmanhsx.3 rmanhsx.4 rmanhsx rmanhsval wph cX vu
      cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima wcel cX vy vu cc cP vu
      cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH
      cfv vy cv caddc co cmpt cfv cc cc0 csn cdif wcel cX vy vu cc cP vu cv c2
      cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv
      vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel rmanhsx.4 wph vy vu
      cP cA cH cX rmanhsx.1 rmanhsx.2 rmanhsx.3 rmctrl113 rmws363 eqeltrrd cP
      cX c2 cexp co caddc co cH cfv cX caddc co cc cc0 eldifsn rmfsx066 $.
$}
