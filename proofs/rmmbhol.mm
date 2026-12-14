  $( Analyticity of a continuous square root. Localize the quotient of
    differences where the sum of the two root values does not vanish. $)
${
  rmmba1.1 $e |- ( ph -> X e. CC ) $.
  rmmba1.2 $e |- ( ph -> ( X ^ 2 ) = Y ) $.
  rmmba1.3 $e |- ( ph -> Y =/= 0 ) $.
  $( Twice a square root is nonzero when its square is nonzero. $)
  rmmba1 $p |- ( ph -> ( X + X ) =/= 0 ) $=
    wph cX c2 cmul co cX cX caddc co cc0 wph cX rmmba1.1 times2d wph cX c2
      rmmba1.1 wph 2cnd wph cX cX rmmba1.1 rmmba1.1 wph cX c2 cexp co cX cX
      cmul co cc0 wph cX rmmba1.1 sqvald wph cX c2 cexp co cY cc0 rmmba1.2
      rmmba1.3 eqnetrd eqnetrrd mulne0bad c2 cc0 wne wph 2ne0 a1i mulne0d
      eqnetrrd $.
$}

${
  rmmba2.1 $e |- ( ph -> X e. CC ) $.
  rmmba2.2 $e |- ( ph -> Y e. CC ) $.
  rmmba2.3 $e |- ( ph -> D e. CC ) $.
  rmmba2.4 $e |- ( ph -> D =/= 0 ) $.
  rmmba2.5 $e |- ( ph -> ( X ^ 2 ) = M ) $.
  rmmba2.6 $e |- ( ph -> ( Y ^ 2 ) = N ) $.
  rmmba2.7 $e |- ( ph -> ( X + Y ) =/= 0 ) $.
  $( Factor a difference of squares to recover the difference quotient of the
    root. $)
  rmmba2 $p |- ( ph -> ( ( ( M - N ) / D ) / ( X + Y ) ) = ( ( X - Y ) / D ) )
    $=
    wph cM cN cmin co cD cdiv co cX cY caddc co cdiv co cX cY caddc co cX cY
      cmin co cD cdiv co cmul co cX cY caddc co cdiv co cX cY cmin co cD cdiv
      co wph cM cN cmin co cD cdiv co cX cY caddc co cX cY cmin co cD cdiv co
      cmul co cX cY caddc co cdiv wph cM cN cmin co cD cdiv co cX cY caddc co
      cX cY cmin co cmul co cD cdiv co cX cY caddc co cX cY cmin co cD cdiv co
      cmul co wph cM cN cmin co cX cY caddc co cX cY cmin co cmul co cD cdiv
      wph cM cN cmin co cX c2 cexp co cY c2 cexp co cmin co cX cY caddc co cX
      cY cmin co cmul co wph cX c2 cexp co cY c2 cexp co cmin co cM cN cmin co
      wph cX c2 cexp co cM cY c2 cexp co cN cmin rmmba2.5 rmmba2.6 oveq12d
      eqcomd wph cX cc wcel cY cc wcel cX c2 cexp co cY c2 cexp co cmin co cX
      cY caddc co cX cY cmin co cmul co wceq rmmba2.1 rmmba2.2 cX cY subsq
      syl2anc eqtrd oveq1d wph cX cY caddc co cX cY cmin co cD wph cX cY
      rmmba2.1 rmmba2.2 addcld wph cX cY rmmba2.1 rmmba2.2 subcld rmmba2.3
      rmmba2.4 divassd eqtrd oveq1d wph cX cY cmin co cD cdiv co cX cY caddc
      co wph cX cY cmin co cD wph cX cY rmmba2.1 rmmba2.2 subcld rmmba2.3
      rmmba2.4 divcld wph cX cY rmmba2.1 rmmba2.2 addcld rmmba2.7 divcan3d
      eqtrd $.
$}

${
  $d u A $.
  $d u H $.
  $d u B $.
  $d u ph $.
  $d u x $.
  rmmbnh.1 $e |- ( ph -> H e. ( A -cn-> CC ) ) $.
  rmmbnh.2 $e |- ( ph -> B e. A ) $.
  $( The sum of the root function with its value at the reference point is
    continuous. $)
  rmmbnh $p |- ( ph -> ( u e. A |-> ( ( H ` u ) + ( H ` B ) ) ) e. ( A -cn->
    CC ) ) $=
    wph vu vu cv cH cfv cB cH cfv cA wph vu cA cc cA cH vu cH nfcv rmmbnh.1 cA
      cA wss wph cA ssid a1i cncfmptss wph vu cA cB cH cfv cc wph cH cA cc
      ccncf co wcel cA cc wss rmmbnh.1 cA cc cH cncfrss syl wph cA cc cB cH
      wph cH cA cc ccncf co wcel cA cc cH wf rmmbnh.1 cA cc cH cncff syl
      rmmbnh.2 ffvelcdmd cc cc wss wph cc ssid a1i constcncfg addcncf $.
  $( The locus where the sum is nonzero is relatively open. $)
  rmmbnhop $p |- ( ph -> ( `' ( u e. A |-> ( ( H ` u ) + ( H ` B ) ) ) " ( CC
    \ { 0 } ) ) e. ( ( TopOpen ` CCfld ) |`t A ) ) $=
    wph vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnfld ctopn cfv cA crest
      co ccnfld ctopn cfv cc crest co ccn co wcel cc cc0 csn cdif ccnfld ctopn
      cfv cc crest co wcel vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc
      cc0 csn cdif cima ccnfld ctopn cfv cA crest co wcel wph vu cA vu cv cH
      cfv cB cH cfv caddc co cmpt cA cc ccncf co ccnfld ctopn cfv cA crest co
      ccnfld ctopn cfv cc crest co ccn co wph vu cA cB cH rmmbnh.1 rmmbnh.2
      rmmbnh wph cA cc wss cc cc wss cA cc ccncf co ccnfld ctopn cfv cA crest
      co ccnfld ctopn cfv cc crest co ccn co wceq wph cH cA cc ccncf co wcel
      cA cc wss rmmbnh.1 cA cc cH cncfrss syl cc cc wss wph cc ssid a1i cA cc
      ccnfld ctopn cfv ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cc crest
      co ccnfld ctopn cfv eqid ccnfld ctopn cfv cA crest co eqid ccnfld ctopn
      cfv cc crest co eqid cncfcn syl2anc eleqtrd cc cc0 csn cdif ccnfld ctopn
      cfv ccnfld ctopn cfv cc crest co cnn0opn ccnfld ctopn cfv ctop wcel
      ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid
      ax-mp eleqtrri cc cc0 csn cdif vu cA vu cv cH cfv cB cH cfv caddc co
      cmpt ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cc crest co cnima
      sylancl $.
  $( This locus lies in the original domain. $)
  rmmbnhss $p |- ( ph -> ( `' ( u e. A |-> ( ( H ` u ) + ( H ` B ) ) ) " ( CC
    \ { 0 } ) ) C_ A ) $=
    wph ccnfld ctopn cfv cA crest co cA ctopon cfv wcel vu cA vu cv cH cfv cB
      cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima ccnfld ctopn cfv cA crest
      co wcel vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif
      cima cA wss wph ccnfld ctopn cfv cc ctopon cfv wcel cA cc wss ccnfld
      ctopn cfv cA crest co cA ctopon cfv wcel ccnfld ctopn cfv ccnfld ctopn
      cfv eqid cnfldtopon wph cH cA cc ccncf co wcel cA cc wss rmmbnh.1 cA cc
      cH cncfrss syl cA ccnfld ctopn cfv cc resttopon sylancr wph vu cA cB cH
      rmmbnh.1 rmmbnh.2 rmmbnhop vu cA vu cv cH cfv cB cH cfv caddc co cmpt
      ccnv cc cc0 csn cdif cima ccnfld ctopn cfv cA crest co cA toponss
      syl2anc $.
  $( Every point of this relatively open set has nonvanishing sum. $)
  rmmbnhel $p |- ( ( ph /\ x e. ( `' ( u e. A |-> ( ( H ` u ) + ( H ` B ) ) )
    " ( CC \ { 0 } ) ) ) -> ( ( H ` x ) + ( H ` B ) ) e. ( CC \ { 0 } ) ) $=
    wph vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif
      cima wcel wa vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt cfv vx cv
      cH cfv cB cH cfv caddc co cc cc0 csn cdif wph vx cv vu cA vu cv cH cfv
      cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vx cv cA wcel
      vx cv cH cfv cB cH cfv caddc co cc wcel vx cv vu cA vu cv cH cfv cB cH
      cfv caddc co cmpt cfv vx cv cH cfv cB cH cfv caddc co wceq wph vx cv vu
      cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima wcel
      wa vx cv cA wcel vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt cfv cc
      cc0 csn cdif wcel wph vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt
      ccnv cc cc0 csn cdif cima wcel wa vx cv vu cA vu cv cH cfv cB cH cfv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel vx cv cA wcel vx cv vu cA
      vu cv cH cfv cB cH cfv caddc co cmpt cfv cc cc0 csn cdif wcel wa wph vx
      cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima
      wcel simpr wph vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc
      cc0 csn cdif cima wcel vx cv cA wcel vx cv vu cA vu cv cH cfv cB cH cfv
      caddc co cmpt cfv cc cc0 csn cdif wcel wa wb vx cv vu cA vu cv cH cfv cB
      cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wph vu cA vu cv cH
      cfv cB cH cfv caddc co cmpt cA wfn vx cv vu cA vu cv cH cfv cB cH cfv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel vx cv cA wcel vx cv vu cA
      vu cv cH cfv cB cH cfv caddc co cmpt cfv cc cc0 csn cdif wcel wa wb wph
      cA cc vu cA vu cv cH cfv cB cH cfv caddc co cmpt wph vu cA vu cv cH cfv
      cB cH cfv caddc co cmpt cA cc ccncf co wcel cA cc vu cA vu cv cH cfv cB
      cH cfv caddc co cmpt wf wph vu cA cB cH rmmbnh.1 rmmbnh.2 rmmbnh cA cc
      vu cA vu cv cH cfv cB cH cfv caddc co cmpt cncff syl ffnd cA vx cv cc
      cc0 csn cdif vu cA vu cv cH cfv cB cH cfv caddc co cmpt elpreima syl
      adantr mpbid simpld wph vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt
      ccnv cc cc0 csn cdif cima wcel wa vx cv cH cfv cB cH cfv wph vx cv vu cA
      vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa
      cA cc vx cv cH wph cA cc cH wf vx cv vu cA vu cv cH cfv cB cH cfv caddc
      co cmpt ccnv cc cc0 csn cdif cima wcel wph cH cA cc ccncf co wcel cA cc
      cH wf rmmbnh.1 cA cc cH cncff syl adantr wph vx cv vu cA vu cv cH cfv cB
      cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vx cv cA wcel vx
      cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt cfv cc cc0 csn cdif wcel
      wph vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn
      cdif cima wcel wa vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv
      cc cc0 csn cdif cima wcel vx cv cA wcel vx cv vu cA vu cv cH cfv cB cH
      cfv caddc co cmpt cfv cc cc0 csn cdif wcel wa wph vx cv vu cA vu cv cH
      cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima wcel simpr wph vx
      cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima
      wcel vx cv cA wcel vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt cfv
      cc cc0 csn cdif wcel wa wb vx cv vu cA vu cv cH cfv cB cH cfv caddc co
      cmpt ccnv cc cc0 csn cdif cima wcel wph vu cA vu cv cH cfv cB cH cfv
      caddc co cmpt cA wfn vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt
      ccnv cc cc0 csn cdif cima wcel vx cv cA wcel vx cv vu cA vu cv cH cfv cB
      cH cfv caddc co cmpt cfv cc cc0 csn cdif wcel wa wb wph cA cc vu cA vu
      cv cH cfv cB cH cfv caddc co cmpt wph vu cA vu cv cH cfv cB cH cfv caddc
      co cmpt cA cc ccncf co wcel cA cc vu cA vu cv cH cfv cB cH cfv caddc co
      cmpt wf wph vu cA cB cH rmmbnh.1 rmmbnh.2 rmmbnh cA cc vu cA vu cv cH
      cfv cB cH cfv caddc co cmpt cncff syl ffnd cA vx cv cc cc0 csn cdif vu
      cA vu cv cH cfv cB cH cfv caddc co cmpt elpreima syl adantr mpbid simpld
      ffvelcdmd wph cB cH cfv cc wcel vx cv vu cA vu cv cH cfv cB cH cfv caddc
      co cmpt ccnv cc cc0 csn cdif cima wcel wph cA cc cB cH wph cH cA cc
      ccncf co wcel cA cc cH wf rmmbnh.1 cA cc cH cncff syl rmmbnh.2 ffvelcdmd
      adantr addcld vu vx cv vu cv cH cfv cB cH cfv caddc co vx cv cH cfv cB
      cH cfv caddc co cA cc vu cA vu cv cH cfv cB cH cfv caddc co cmpt vu cv
      vx cv wceq vu cv cH cfv vx cv cH cfv cB cH cfv caddc vu cv vx cv cH
      fveq2 oveq1d vu cA vu cv cH cfv cB cH cfv caddc co cmpt eqid fvmptg
      syl2anc wph vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0
      csn cdif cima wcel wa vx cv cA wcel vx cv vu cA vu cv cH cfv cB cH cfv
      caddc co cmpt cfv cc cc0 csn cdif wcel wph vx cv vu cA vu cv cH cfv cB
      cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vx cv vu cA vu cv
      cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima wcel vx cv cA
      wcel vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt cfv cc cc0 csn
      cdif wcel wa wph vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv
      cc cc0 csn cdif cima wcel simpr wph vx cv vu cA vu cv cH cfv cB cH cfv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel vx cv cA wcel vx cv vu cA
      vu cv cH cfv cB cH cfv caddc co cmpt cfv cc cc0 csn cdif wcel wa wb vx
      cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima
      wcel wph vu cA vu cv cH cfv cB cH cfv caddc co cmpt cA wfn vx cv vu cA
      vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif cima wcel vx
      cv cA wcel vx cv vu cA vu cv cH cfv cB cH cfv caddc co cmpt cfv cc cc0
      csn cdif wcel wa wb wph cA cc vu cA vu cv cH cfv cB cH cfv caddc co cmpt
      wph vu cA vu cv cH cfv cB cH cfv caddc co cmpt cA cc ccncf co wcel cA cc
      vu cA vu cv cH cfv cB cH cfv caddc co cmpt wf wph vu cA cB cH rmmbnh.1
      rmmbnh.2 rmmbnh cA cc vu cA vu cv cH cfv cB cH cfv caddc co cmpt cncff
      syl ffnd cA vx cv cc cc0 csn cdif vu cA vu cv cH cfv cB cH cfv caddc co
      cmpt elpreima syl adantr mpbid simprd eqeltrrd $.
  rmmbnhat.3 $e |- ( ph -> ( ( H ` B ) + ( H ` B ) ) =/= 0 ) $.
  $( If the sum at B does not vanish, its nonvanishing locus contains B. $)
  rmmbnhat $p |- ( ph -> B e. ( `' ( u e. A |-> ( ( H ` u ) + ( H ` B ) ) ) "
    ( CC \ { 0 } ) ) ) $=
    wph cB vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif
      cima wcel cB cA wcel cB vu cA vu cv cH cfv cB cH cfv caddc co cmpt cfv
      cc cc0 csn cdif wcel rmmbnh.2 wph cB vu cA vu cv cH cfv cB cH cfv caddc
      co cmpt cfv cB cH cfv cB cH cfv caddc co cc cc0 csn cdif wph cB cA wcel
      cB cH cfv cB cH cfv caddc co cc wcel cB vu cA vu cv cH cfv cB cH cfv
      caddc co cmpt cfv cB cH cfv cB cH cfv caddc co wceq rmmbnh.2 wph cB cH
      cfv cB cH cfv wph cA cc cB cH wph cH cA cc ccncf co wcel cA cc cH wf
      rmmbnh.1 cA cc cH cncff syl rmmbnh.2 ffvelcdmd wph cA cc cB cH wph cH cA
      cc ccncf co wcel cA cc cH wf rmmbnh.1 cA cc cH cncff syl rmmbnh.2
      ffvelcdmd addcld vu cB vu cv cH cfv cB cH cfv caddc co cB cH cfv cB cH
      cfv caddc co cA cc vu cA vu cv cH cfv cB cH cfv caddc co cmpt vu cv cB
      wceq vu cv cH cfv cB cH cfv cB cH cfv caddc vu cv cB cH fveq2 oveq1d vu
      cA vu cv cH cfv cB cH cfv caddc co cmpt eqid fvmptg syl2anc wph cB cH
      cfv cB cH cfv caddc co cc wcel cB cH cfv cB cH cfv caddc co cc0 wne wa
      cB cH cfv cB cH cfv caddc co cc cc0 csn cdif wcel wph cB cH cfv cB cH
      cfv caddc co cc wcel cB cH cfv cB cH cfv caddc co cc0 wne wph cB cH cfv
      cB cH cfv wph cA cc cB cH wph cH cA cc ccncf co wcel cA cc cH wf
      rmmbnh.1 cA cc cH cncff syl rmmbnh.2 ffvelcdmd wph cA cc cB cH wph cH cA
      cc ccncf co wcel cA cc cH wf rmmbnh.1 cA cc cH cncff syl rmmbnh.2
      ffvelcdmd addcld rmmbnhat.3 jca cB cH cfv cB cH cfv caddc co cc cc0
      eldifsn sylibr eqeltrd wph vu cA vu cv cH cfv cB cH cfv caddc co cmpt cA
      wfn cB vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0 csn cdif
      cima wcel cB cA wcel cB vu cA vu cv cH cfv cB cH cfv caddc co cmpt cfv
      cc cc0 csn cdif wcel wa wb wph cA cc vu cA vu cv cH cfv cB cH cfv caddc
      co cmpt wph vu cA vu cv cH cfv cB cH cfv caddc co cmpt cA cc ccncf co
      wcel cA cc vu cA vu cv cH cfv cB cH cfv caddc co cmpt wf wph vu cA cB cH
      rmmbnh.1 rmmbnh.2 rmmbnh cA cc vu cA vu cv cH cfv cB cH cfv caddc co
      cmpt cncff syl ffnd cA cB cc cc0 csn cdif vu cA vu cv cH cfv cB cH cfv
      caddc co cmpt elpreima syl mpbir2and $.
$}

${
  rmmblimr.1 $e |- ( ph -> A C_ CC ) $.
  rmmblimr.2 $e |- ( ph -> B e. A ) $.
  rmmblimr.3 $e |- ( ph -> V e. ( ( TopOpen ` CCfld ) |`t A ) ) $.
  rmmblimr.4 $e |- ( ph -> V C_ A ) $.
  rmmblimr.5 $e |- ( ph -> B e. V ) $.
  rmmblimr.6 $e |- ( ph -> F : ( A \ { B } ) --> CC ) $.
  $( A punctured-domain limit is unchanged on a relatively open neighborhood
    of the point. $)
  rmmblimr $p |- ( ph -> ( ( F |` ( V \ { B } ) ) limCC B ) = ( F limCC B ) )
    $=
    wph cA cB csn cdif cB cV cB csn cdif cF ccnfld ctopn cfv cA cB csn cdif cB
      csn cun crest co ccnfld ctopn cfv rmmblimr.6 wph cV cA wss cV cB csn
      cdif cA cB csn cdif wss rmmblimr.4 cV cA cB csn ssdif syl wph cA cB csn
      cdif cA cc cA cB csn difss rmmblimr.1 sstrid ccnfld ctopn cfv eqid
      ccnfld ctopn cfv cA cB csn cdif cB csn cun crest co eqid wph cB cV cV cB
      csn cdif cB csn cun ccnfld ctopn cfv cA cB csn cdif cB csn cun crest co
      cnt cfv cfv rmmblimr.5 wph cV cB csn cdif cB csn cun ccnfld ctopn cfv cA
      cB csn cdif cB csn cun crest co cnt cfv cfv cV ccnfld ctopn cfv cA crest
      co cnt cfv cfv cV wph cV cB csn cdif cB csn cun cV ccnfld ctopn cfv cA
      cB csn cdif cB csn cun crest co cnt cfv ccnfld ctopn cfv cA crest co cnt
      cfv wph ccnfld ctopn cfv cA cB csn cdif cB csn cun crest co ccnfld ctopn
      cfv cA crest co cnt wph cA cB csn cdif cB csn cun cA ccnfld ctopn cfv
      crest wph cB cA wcel cA cB csn cdif cB csn cun cA wceq rmmblimr.2 cA cB
      difsnid syl oveq2d fveq2d wph cB cV wcel cV cB csn cdif cB csn cun cV
      wceq rmmblimr.5 cV cB difsnid syl fveq12d wph cV ccnfld ctopn cfv cA
      crest co wcel cV ccnfld ctopn cfv cA crest co cnt cfv cfv cV wceq
      rmmblimr.3 wph ccnfld ctopn cfv cA crest co ctop wcel cV ccnfld ctopn
      cfv cA crest co cuni wss cV ccnfld ctopn cfv cA crest co wcel cV ccnfld
      ctopn cfv cA crest co cnt cfv cfv cV wceq wb wph ccnfld ctopn cfv cA
      crest co cA ctopon cfv wcel ccnfld ctopn cfv cA crest co ctop wcel wph
      ccnfld ctopn cfv cc ctopon cfv wcel cA cc wss ccnfld ctopn cfv cA crest
      co cA ctopon cfv wcel ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopon
      rmmblimr.1 cA ccnfld ctopn cfv cc resttopon sylancr cA ccnfld ctopn cfv
      cA crest co topontop syl wph cV ccnfld ctopn cfv cA crest co wcel cV
      ccnfld ctopn cfv cA crest co cuni wss rmmblimr.3 cV ccnfld ctopn cfv cA
      crest co elssuni syl cV ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cA
      crest co cuni ccnfld ctopn cfv cA crest co cuni eqid isopn3 syl2anc
      mpbid eqtrd eleqtrrd limcres $.
$}

${
  $d x ph $.
  $d x A $.
  $d x B $.
  $d x V $.
  rmmblimm.1 $e |- ( ph -> A C_ CC ) $.
  rmmblimm.2 $e |- ( ph -> B e. A ) $.
  rmmblimm.3 $e |- ( ph -> V e. ( ( TopOpen ` CCfld ) |`t A ) ) $.
  rmmblimm.4 $e |- ( ph -> V C_ A ) $.
  rmmblimm.5 $e |- ( ph -> B e. V ) $.
  rmmblimm.6 $e |- ( ph -> ( x e. ( A \ { B } ) |-> X ) : ( A \ { B } ) --> CC
    ) $.
  $( Locality of a limit written as a punctured mapping. $)
  rmmblimm $p |- ( ph -> ( ( x e. ( V \ { B } ) |-> X ) limCC B ) = ( ( x e. (
    A \ { B } ) |-> X ) limCC B ) ) $=
    wph vx cA cB csn cdif cX cmpt cV cB csn cdif cres cB climc co vx cV cB csn
      cdif cX cmpt cB climc co vx cA cB csn cdif cX cmpt cB climc co wph vx cA
      cB csn cdif cX cmpt cV cB csn cdif cres vx cV cB csn cdif cX cmpt cB
      climc wph vx cA cB csn cdif cV cB csn cdif cX wph cV cA wss cV cB csn
      cdif cA cB csn cdif wss rmmblimm.4 cV cA cB csn ssdif syl resmptd oveq1d
      wph cA cB vx cA cB csn cdif cX cmpt cV rmmblimm.1 rmmblimm.2 rmmblimm.3
      rmmblimm.4 rmmblimm.5 rmmblimm.6 rmmblimr eqtr3d $.
$}

${
  $d x ph $.
  $d x A $.
  $d x B $.
  $d x V $.
  $d x H $.
  rmmblims.1 $e |- ( ph -> H e. ( A -cn-> CC ) ) $.
  rmmblims.2 $e |- ( ph -> B e. A ) $.
  rmmblims.3 $e |- ( ph -> V C_ A ) $.
  rmmblims.4 $e |- ( ph -> B e. V ) $.
  $( On each punctured neighborhood the sum converges to twice the value of
    the continuous function. $)
  rmmblims $p |- ( ph -> ( ( H ` B ) + ( H ` B ) ) e. ( ( x e. ( V \ { B } )
    |-> ( ( H ` x ) + ( H ` B ) ) ) limCC B ) ) $=
    wph cB cH cfv cB cH cfv caddc co vx cV vx cv cH cfv cB cH cfv caddc co
      cmpt cV cB csn cdif cres cB climc co vx cV cB csn cdif vx cv cH cfv cB
      cH cfv caddc co cmpt cB climc co wph vx cV vx cv cH cfv cB cH cfv caddc
      co cmpt cB climc co vx cV vx cv cH cfv cB cH cfv caddc co cmpt cV cB csn
      cdif cres cB climc co cB cH cfv cB cH cfv caddc co cB cV cB csn cdif vx
      cV vx cv cH cfv cB cH cfv caddc co cmpt limcresi wph vx cV cB cc vx cv
      cH cfv cB cH cfv caddc co cB cH cfv cB cH cfv caddc co wph vx vx cv cH
      cfv cB cH cfv cV wph vx cA cc cV cH vx cH nfcv rmmblims.1 rmmblims.3
      cncfmptss wph vx cV cB cH cfv cc wph cV cA cc rmmblims.3 wph cH cA cc
      ccncf co wcel cA cc wss rmmblims.1 cA cc cH cncfrss syl sstrd wph cA cc
      cB cH wph cH cA cc ccncf co wcel cA cc cH wf rmmblims.1 cA cc cH cncff
      syl rmmblims.2 ffvelcdmd cc cc wss wph cc ssid a1i constcncfg addcncf
      rmmblims.4 vx cv cB wceq vx cv cH cfv cB cH cfv cB cH cfv caddc vx cv cB
      cH fveq2 oveq1d cnmptlimc sselid wph vx cV vx cv cH cfv cB cH cfv caddc
      co cmpt cV cB csn cdif cres vx cV cB csn cdif vx cv cH cfv cB cH cfv
      caddc co cmpt cB climc wph vx cV cV cB csn cdif vx cv cH cfv cB cH cfv
      caddc co cV cB csn cdif cV wss wph cV cB csn difss a1i resmptd oveq1d
      eleqtrd $.
$}

${
  $d x A $.
  $d x B $.
  $d x F $.
  $d x ph $.
  rmmbslc.1 $e |- ( ph -> A C_ CC ) $.
  rmmbslc.2 $e |- ( ph -> B e. A ) $.
  rmmbslc.3 $e |- ( ph -> F : A --> CC ) $.
  $( The ordinary difference quotient is complex on the punctured domain. $)
  rmmbslc $p |- ( ( ph /\ x e. ( A \ { B } ) ) -> ( ( ( F ` x ) - ( F ` B ) )
    / ( x - B ) ) e. CC ) $=
    wph vx cv cA cB csn cdif wcel wa vx cv cF cfv cB cF cfv cmin co vx cv cB
      cmin co wph vx cv cA cB csn cdif wcel wa vx cv cF cfv cB cF cfv wph vx
      cv cA cB csn cdif wcel wa cA cc vx cv cF wph cA cc cF wf vx cv cA cB csn
      cdif wcel rmmbslc.3 adantr wph vx cv cA cB csn cdif wcel wa vx cv cA
      wcel vx cv cB wne wph vx cv cA cB csn cdif wcel wa vx cv cA cB csn cdif
      wcel vx cv cA wcel vx cv cB wne wa wph vx cv cA cB csn cdif wcel simpr
      vx cv cA cB eldifsn sylib simpld ffvelcdmd wph cB cF cfv cc wcel vx cv
      cA cB csn cdif wcel wph cA cc cB cF rmmbslc.3 rmmbslc.2 ffvelcdmd adantr
      subcld wph vx cv cA cB csn cdif wcel wa vx cv cB wph vx cv cA cB csn
      cdif wcel wa cA cc vx cv wph cA cc wss vx cv cA cB csn cdif wcel
      rmmbslc.1 adantr wph vx cv cA cB csn cdif wcel wa vx cv cA wcel vx cv cB
      wne wph vx cv cA cB csn cdif wcel wa vx cv cA cB csn cdif wcel vx cv cA
      wcel vx cv cB wne wa wph vx cv cA cB csn cdif wcel simpr vx cv cA cB
      eldifsn sylib simpld sseldd wph cB cc wcel vx cv cA cB csn cdif wcel wph
      cA cc cB rmmbslc.1 rmmbslc.2 sseldd adantr subcld wph vx cv cA cB csn
      cdif wcel wa vx cv cB wph vx cv cA cB csn cdif wcel wa cA cc vx cv wph
      cA cc wss vx cv cA cB csn cdif wcel rmmbslc.1 adantr wph vx cv cA cB csn
      cdif wcel wa vx cv cA wcel vx cv cB wne wph vx cv cA cB csn cdif wcel wa
      vx cv cA cB csn cdif wcel vx cv cA wcel vx cv cB wne wa wph vx cv cA cB
      csn cdif wcel simpr vx cv cA cB eldifsn sylib simpld sseldd wph cB cc
      wcel vx cv cA cB csn cdif wcel wph cA cc cB rmmbslc.1 rmmbslc.2 sseldd
      adantr wph vx cv cA cB csn cdif wcel wa vx cv cA wcel vx cv cB wne wph
      vx cv cA cB csn cdif wcel wa vx cv cA cB csn cdif wcel vx cv cA wcel vx
      cv cB wne wa wph vx cv cA cB csn cdif wcel simpr vx cv cA cB eldifsn
      sylib simprd subne0d divcld $.
  $( The quotient is a function on that domain. $)
  rmmbslf $p |- ( ph -> ( x e. ( A \ { B } ) |-> ( ( ( F ` x ) - ( F ` B ) ) /
    ( x - B ) ) ) : ( A \ { B } ) --> CC ) $=
    wph vx cA cB csn cdif vx cv cF cfv cB cF cfv cmin co vx cv cB cmin co cdiv
      co cc wph vx cA cB cF rmmbslc.1 rmmbslc.2 rmmbslc.3 rmmbslc fmpttd $.
$}

${
  $d x A $.
  $d x B $.
  $d x G $.
  $d x ph $.
  rmmbslv.1 $e |- ( ph -> A C_ CC ) $.
  rmmbslv.2 $e |- ( ph -> G : A --> CC ) $.
  rmmbslv.3 $e |- ( ph -> B e. dom ( CC _D G ) ) $.
  $( Differentiability supplies the interior condition and the difference
    quotient limit. $)
  rmmbslv $p |- ( ph -> ( B e. ( ( int ` ( ( TopOpen ` CCfld ) |`t CC ) ) ` A
    ) /\ ( ( CC _D G ) ` B ) e. ( ( x e. ( A \ { B } ) |-> ( ( ( G ` x ) - ( G
    ` B ) ) / ( x - B ) ) ) limCC B ) ) ) $=
    wph cB cB cc cG cdv co cfv cc cG cdv co wbr cB cA ccnfld ctopn cfv cc
      crest co cnt cfv cfv wcel cB cc cG cdv co cfv vx cA cB csn cdif vx cv cG
      cfv cB cG cfv cmin co vx cv cB cmin co cdiv co cmpt cB climc co wcel wa
      wph cc cG cdv co cdm cc cc cG cdv co wf cB cc cG cdv co cdm wcel cB cB
      cc cG cdv co cfv cc cG cdv co wbr cG dvfcn rmmbslv.3 cc cG cdv co cdm cc
      cc cG cdv co cB ffvbr sylancr wph vx cA cB cB cc cG cdv co cfv cc ccnfld
      ctopn cfv cc crest co cG vx cA cB csn cdif vx cv cG cfv cB cG cfv cmin
      co vx cv cB cmin co cdiv co cmpt ccnfld ctopn cfv ccnfld ctopn cfv cc
      crest co eqid ccnfld ctopn cfv eqid vx cA cB csn cdif vx cv cG cfv cB cG
      cfv cmin co vx cv cB cmin co cdiv co cmpt eqid cc cc wss wph cc ssid a1i
      rmmbslv.2 rmmbslv.1 eldv mpbid $.
$}

${
  $d x ph $.
  $d x A $.
  $d x B $.
  $d x G $.
  $d x H $.
  $d x V $.
  rmmbloc.1 $e |- ( ph -> H e. ( A -cn-> CC ) ) $.
  rmmbloc.2 $e |- ( ph -> G : A --> CC ) $.
  rmmbloc.3 $e |- ( ph -> B e. A ) $.
  rmmbloc.4 $e |- ( ph -> B e. dom ( CC _D G ) ) $.
  rmmbloc.5 $e |- ( ph -> ( ( H ` B ) + ( H ` B ) ) =/= 0 ) $.
  rmmbloc.6 $e |- ( ph -> ( ( H ` B ) ^ 2 ) = ( G ` B ) ) $.
  rmmbloc.7 $e |- ( ph -> V e. ( ( TopOpen ` CCfld ) |`t A ) ) $.
  rmmbloc.8 $e |- ( ph -> V C_ A ) $.
  rmmbloc.9 $e |- ( ph -> B e. V ) $.
  rmmbloc.10 $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( G ` x ) ) $.
  rmmbloc.11 $e |- ( ( ph /\ x e. V ) -> ( ( H ` x ) + ( H ` B ) ) e. ( CC \ {
    0 } ) ) $.
  $( The quotient of the difference quotient of G by the sum agrees locally
    with the difference quotient of H. $)
  rmmbloc $p |- ( ph -> ( x e. ( V \ { B } ) |-> ( ( ( ( G ` x ) - ( G ` B ) )
    / ( x - B ) ) / ( ( H ` x ) + ( H ` B ) ) ) ) = ( x e. ( V \ { B } ) |-> (
    ( ( H ` x ) - ( H ` B ) ) / ( x - B ) ) ) ) $=
    wph vx cV cB csn cdif vx cv cG cfv cB cG cfv cmin co vx cv cB cmin co cdiv
      co vx cv cH cfv cB cH cfv caddc co cdiv co vx cv cH cfv cB cH cfv cmin
      co vx cv cB cmin co cdiv co wph vx cv cV cB csn cdif wcel wa vx cv cB
      cmin co vx cv cG cfv cB cG cfv vx cv cH cfv cB cH cfv wph vx cv cV cB
      csn cdif wcel wa cA cc vx cv cH wph cA cc cH wf vx cv cV cB csn cdif
      wcel wph cH cA cc ccncf co wcel cA cc cH wf rmmbloc.1 cA cc cH cncff syl
      adantr wph vx cv cV cB csn cdif wcel wa cV cA vx cv wph cV cA wss vx cv
      cV cB csn cdif wcel rmmbloc.8 adantr wph vx cv cV cB csn cdif wcel wa vx
      cv cV wcel vx cv cB wne wph vx cv cV cB csn cdif wcel wa vx cv cV cB csn
      cdif wcel vx cv cV wcel vx cv cB wne wa wph vx cv cV cB csn cdif wcel
      simpr vx cv cV cB eldifsn sylib simpld sseldd ffvelcdmd wph cB cH cfv cc
      wcel vx cv cV cB csn cdif wcel wph cA cc cB cH wph cH cA cc ccncf co
      wcel cA cc cH wf rmmbloc.1 cA cc cH cncff syl rmmbloc.3 ffvelcdmd adantr
      wph vx cv cV cB csn cdif wcel wa vx cv cB wph vx cv cV cB csn cdif wcel
      wa cA cc vx cv wph cA cc wss vx cv cV cB csn cdif wcel wph cH cA cc
      ccncf co wcel cA cc wss rmmbloc.1 cA cc cH cncfrss syl adantr wph vx cv
      cV cB csn cdif wcel wa cV cA vx cv wph cV cA wss vx cv cV cB csn cdif
      wcel rmmbloc.8 adantr wph vx cv cV cB csn cdif wcel wa vx cv cV wcel vx
      cv cB wne wph vx cv cV cB csn cdif wcel wa vx cv cV cB csn cdif wcel vx
      cv cV wcel vx cv cB wne wa wph vx cv cV cB csn cdif wcel simpr vx cv cV
      cB eldifsn sylib simpld sseldd sseldd wph cB cc wcel vx cv cV cB csn
      cdif wcel wph cA cc cB wph cH cA cc ccncf co wcel cA cc wss rmmbloc.1 cA
      cc cH cncfrss syl rmmbloc.3 sseldd adantr subcld wph vx cv cV cB csn
      cdif wcel wa vx cv cB wph vx cv cV cB csn cdif wcel wa cA cc vx cv wph
      cA cc wss vx cv cV cB csn cdif wcel wph cH cA cc ccncf co wcel cA cc wss
      rmmbloc.1 cA cc cH cncfrss syl adantr wph vx cv cV cB csn cdif wcel wa
      cV cA vx cv wph cV cA wss vx cv cV cB csn cdif wcel rmmbloc.8 adantr wph
      vx cv cV cB csn cdif wcel wa vx cv cV wcel vx cv cB wne wph vx cv cV cB
      csn cdif wcel wa vx cv cV cB csn cdif wcel vx cv cV wcel vx cv cB wne wa
      wph vx cv cV cB csn cdif wcel simpr vx cv cV cB eldifsn sylib simpld
      sseldd sseldd wph cB cc wcel vx cv cV cB csn cdif wcel wph cA cc cB wph
      cH cA cc ccncf co wcel cA cc wss rmmbloc.1 cA cc cH cncfrss syl
      rmmbloc.3 sseldd adantr wph vx cv cV cB csn cdif wcel wa vx cv cV wcel
      vx cv cB wne wph vx cv cV cB csn cdif wcel wa vx cv cV cB csn cdif wcel
      vx cv cV wcel vx cv cB wne wa wph vx cv cV cB csn cdif wcel simpr vx cv
      cV cB eldifsn sylib simprd subne0d wph vx cv cV cB csn cdif wcel vx cv
      cA wcel vx cv cH cfv c2 cexp co vx cv cG cfv wceq wph vx cv cV cB csn
      cdif wcel wa cV cA vx cv wph cV cA wss vx cv cV cB csn cdif wcel
      rmmbloc.8 adantr wph vx cv cV cB csn cdif wcel wa vx cv cV wcel vx cv cB
      wne wph vx cv cV cB csn cdif wcel wa vx cv cV cB csn cdif wcel vx cv cV
      wcel vx cv cB wne wa wph vx cv cV cB csn cdif wcel simpr vx cv cV cB
      eldifsn sylib simpld sseldd rmmbloc.10 syldan wph cB cH cfv c2 cexp co
      cB cG cfv wceq vx cv cV cB csn cdif wcel rmmbloc.6 adantr wph vx cv cV
      cB csn cdif wcel wa vx cv cH cfv cB cH cfv caddc co cc wcel vx cv cH cfv
      cB cH cfv caddc co cc0 wne wph vx cv cV cB csn cdif wcel wa vx cv cH cfv
      cB cH cfv caddc co cc cc0 csn cdif wcel vx cv cH cfv cB cH cfv caddc co
      cc wcel vx cv cH cfv cB cH cfv caddc co cc0 wne wa wph vx cv cV cB csn
      cdif wcel vx cv cV wcel vx cv cH cfv cB cH cfv caddc co cc cc0 csn cdif
      wcel wph vx cv cV cB csn cdif wcel wa vx cv cV wcel vx cv cB wne wph vx
      cv cV cB csn cdif wcel wa vx cv cV cB csn cdif wcel vx cv cV wcel vx cv
      cB wne wa wph vx cv cV cB csn cdif wcel simpr vx cv cV cB eldifsn sylib
      simpld rmmbloc.11 syldan vx cv cH cfv cB cH cfv caddc co cc cc0 eldifsn
      sylib simprd rmmba2 mpteq2dva $.
  $( Take the limit on the punctured neighborhood and transfer it to the
    original domain to obtain a complex derivative. $)
  rmmblocal $p |- ( ph -> B ( CC _D H ) ( ( ( CC _D G ) ` B ) / ( ( H ` B ) +
    ( H ` B ) ) ) ) $=
    wph cB cB cc cG cdv co cfv cB cH cfv cB cH cfv caddc co cdiv co cc cH cdv
      co wbr cB cA ccnfld ctopn cfv cc crest co cnt cfv cfv wcel cB cc cG cdv
      co cfv cB cH cfv cB cH cfv caddc co cdiv co vx cA cB csn cdif vx cv cH
      cfv cB cH cfv cmin co vx cv cB cmin co cdiv co cmpt cB climc co wcel wph
      cB cA ccnfld ctopn cfv cc crest co cnt cfv cfv wcel cB cc cG cdv co cfv
      vx cA cB csn cdif vx cv cG cfv cB cG cfv cmin co vx cv cB cmin co cdiv
      co cmpt cB climc co wcel wph vx cA cB cG wph cH cA cc ccncf co wcel cA
      cc wss rmmbloc.1 cA cc cH cncfrss syl rmmbloc.2 rmmbloc.4 rmmbslv simpld
      wph cB cc cG cdv co cfv cB cH cfv cB cH cfv caddc co cdiv co vx cV cB
      csn cdif vx cv cH cfv cB cH cfv cmin co vx cv cB cmin co cdiv co cmpt cB
      climc co vx cA cB csn cdif vx cv cH cfv cB cH cfv cmin co vx cv cB cmin
      co cdiv co cmpt cB climc co wph cB cc cG cdv co cfv cB cH cfv cB cH cfv
      caddc co cdiv co vx cV cB csn cdif vx cv cG cfv cB cG cfv cmin co vx cv
      cB cmin co cdiv co vx cv cH cfv cB cH cfv caddc co cdiv co cmpt cB climc
      co vx cV cB csn cdif vx cv cH cfv cB cH cfv cmin co vx cv cB cmin co
      cdiv co cmpt cB climc co wph vx cV cB csn cdif vx cv cG cfv cB cG cfv
      cmin co vx cv cB cmin co cdiv co vx cv cH cfv cB cH cfv caddc co cB vx
      cV cB csn cdif vx cv cG cfv cB cG cfv cmin co vx cv cB cmin co cdiv co
      cmpt vx cV cB csn cdif vx cv cH cfv cB cH cfv caddc co cmpt vx cV cB csn
      cdif vx cv cG cfv cB cG cfv cmin co vx cv cB cmin co cdiv co vx cv cH
      cfv cB cH cfv caddc co cdiv co cmpt cB cc cG cdv co cfv cB cH cfv cB cH
      cfv caddc co vx cV cB csn cdif vx cv cG cfv cB cG cfv cmin co vx cv cB
      cmin co cdiv co cmpt eqid vx cV cB csn cdif vx cv cH cfv cB cH cfv caddc
      co cmpt eqid vx cV cB csn cdif vx cv cG cfv cB cG cfv cmin co vx cv cB
      cmin co cdiv co vx cv cH cfv cB cH cfv caddc co cdiv co cmpt eqid wph vx
      cv cV cB csn cdif wcel vx cv cA cB csn cdif wcel vx cv cG cfv cB cG cfv
      cmin co vx cv cB cmin co cdiv co cc wcel wph cV cB csn cdif cA cB csn
      cdif vx cv wph cV cA wss cV cB csn cdif cA cB csn cdif wss rmmbloc.8 cV
      cA cB csn ssdif syl sselda wph vx cA cB cG wph cH cA cc ccncf co wcel cA
      cc wss rmmbloc.1 cA cc cH cncfrss syl rmmbloc.3 rmmbloc.2 rmmbslc syldan
      wph vx cv cV cB csn cdif wcel vx cv cV wcel vx cv cH cfv cB cH cfv caddc
      co cc cc0 csn cdif wcel wph vx cv cV cB csn cdif wcel wa vx cv cV wcel
      vx cv cB wne wph vx cv cV cB csn cdif wcel wa vx cv cV cB csn cdif wcel
      vx cv cV wcel vx cv cB wne wa wph vx cv cV cB csn cdif wcel simpr vx cv
      cV cB eldifsn sylib simpld rmmbloc.11 syldan wph cB cc cG cdv co cfv vx
      cA cB csn cdif vx cv cG cfv cB cG cfv cmin co vx cv cB cmin co cdiv co
      cmpt cB climc co vx cV cB csn cdif vx cv cG cfv cB cG cfv cmin co vx cv
      cB cmin co cdiv co cmpt cB climc co wph cB cA ccnfld ctopn cfv cc crest
      co cnt cfv cfv wcel cB cc cG cdv co cfv vx cA cB csn cdif vx cv cG cfv
      cB cG cfv cmin co vx cv cB cmin co cdiv co cmpt cB climc co wcel wph vx
      cA cB cG wph cH cA cc ccncf co wcel cA cc wss rmmbloc.1 cA cc cH cncfrss
      syl rmmbloc.2 rmmbloc.4 rmmbslv simprd wph vx cA cB cV vx cv cG cfv cB
      cG cfv cmin co vx cv cB cmin co cdiv co wph cH cA cc ccncf co wcel cA cc
      wss rmmbloc.1 cA cc cH cncfrss syl rmmbloc.3 rmmbloc.7 rmmbloc.8
      rmmbloc.9 wph vx cA cB cG wph cH cA cc ccncf co wcel cA cc wss rmmbloc.1
      cA cc cH cncfrss syl rmmbloc.3 rmmbloc.2 rmmbslf rmmblimm eleqtrrd wph
      vx cA cB cH cV rmmbloc.1 rmmbloc.3 rmmbloc.8 rmmbloc.9 rmmblims
      rmmbloc.5 wph vx cv cV cB csn cdif wcel wa vx cv cH cfv cB cH cfv caddc
      co cc wcel vx cv cH cfv cB cH cfv caddc co cc0 wne wph vx cv cV cB csn
      cdif wcel wa vx cv cH cfv cB cH cfv caddc co cc cc0 csn cdif wcel vx cv
      cH cfv cB cH cfv caddc co cc wcel vx cv cH cfv cB cH cfv caddc co cc0
      wne wa wph vx cv cV cB csn cdif wcel vx cv cV wcel vx cv cH cfv cB cH
      cfv caddc co cc cc0 csn cdif wcel wph vx cv cV cB csn cdif wcel wa vx cv
      cV wcel vx cv cB wne wph vx cv cV cB csn cdif wcel wa vx cv cV cB csn
      cdif wcel vx cv cV wcel vx cv cB wne wa wph vx cv cV cB csn cdif wcel
      simpr vx cv cV cB eldifsn sylib simpld rmmbloc.11 syldan vx cv cH cfv cB
      cH cfv caddc co cc cc0 eldifsn sylib simprd divlimc wph vx cV cB csn
      cdif vx cv cG cfv cB cG cfv cmin co vx cv cB cmin co cdiv co vx cv cH
      cfv cB cH cfv caddc co cdiv co cmpt vx cV cB csn cdif vx cv cH cfv cB cH
      cfv cmin co vx cv cB cmin co cdiv co cmpt cB climc wph vx cA cB cG cH cV
      rmmbloc.1 rmmbloc.2 rmmbloc.3 rmmbloc.4 rmmbloc.5 rmmbloc.6 rmmbloc.7
      rmmbloc.8 rmmbloc.9 rmmbloc.10 rmmbloc.11 rmmbloc oveq1d eleqtrd wph vx
      cA cB cV vx cv cH cfv cB cH cfv cmin co vx cv cB cmin co cdiv co wph cH
      cA cc ccncf co wcel cA cc wss rmmbloc.1 cA cc cH cncfrss syl rmmbloc.3
      rmmbloc.7 rmmbloc.8 rmmbloc.9 wph vx cA cB cH wph cH cA cc ccncf co wcel
      cA cc wss rmmbloc.1 cA cc cH cncfrss syl rmmbloc.3 wph cH cA cc ccncf co
      wcel cA cc cH wf rmmbloc.1 cA cc cH cncff syl rmmbslf rmmblimm eleqtrd
      wph vx cA cB cB cc cG cdv co cfv cB cH cfv cB cH cfv caddc co cdiv co cc
      ccnfld ctopn cfv cc crest co cH vx cA cB csn cdif vx cv cH cfv cB cH cfv
      cmin co vx cv cB cmin co cdiv co cmpt ccnfld ctopn cfv ccnfld ctopn cfv
      cc crest co eqid ccnfld ctopn cfv eqid vx cA cB csn cdif vx cv cH cfv cB
      cH cfv cmin co vx cv cB cmin co cdiv co cmpt eqid cc cc wss wph cc ssid
      a1i wph cH cA cc ccncf co wcel cA cc cH wf rmmbloc.1 cA cc cH cncff syl
      wph cH cA cc ccncf co wcel cA cc wss rmmbloc.1 cA cc cH cncfrss syl eldv
      mpbir2and $.
$}

${
  $d x ph $.
  $d x A $.
  $d x B $.
  $d x G $.
  $d x H $.
  $d u ph $.
  $d u A $.
  $d u B $.
  $d u G $.
  $d u H $.
  $d u x $.
  rmmbdbr.1 $e |- ( ph -> H e. ( A -cn-> CC ) ) $.
  rmmbdbr.2 $e |- ( ph -> G : A --> CC ) $.
  rmmbdbr.3 $e |- ( ph -> B e. A ) $.
  rmmbdbr.4 $e |- ( ph -> B e. dom ( CC _D G ) ) $.
  rmmbdbr.5 $e |- ( ph -> ( G ` B ) =/= 0 ) $.
  rmmbdbr.6 $e |- ( ph -> ( ( H ` B ) ^ 2 ) = ( G ` B ) ) $.
  rmmbdbr.7 $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( G ` x ) ) $.
  $( A continuous root is complex differentiable at any point where its square
    is complex differentiable and nonzero. $)
  rmmbdbr $p |- ( ph -> B ( CC _D H ) ( ( ( CC _D G ) ` B ) / ( ( H ` B ) + (
    H ` B ) ) ) ) $=
    wph vx cA cB cG cH vu cA vu cv cH cfv cB cH cfv caddc co cmpt ccnv cc cc0
      csn cdif cima rmmbdbr.1 rmmbdbr.2 rmmbdbr.3 rmmbdbr.4 wph cB cH cfv cB
      cG cfv wph cA cc cB cH wph cH cA cc ccncf co wcel cA cc cH wf rmmbdbr.1
      cA cc cH cncff syl rmmbdbr.3 ffvelcdmd rmmbdbr.6 rmmbdbr.5 rmmba1
      rmmbdbr.6 wph vu cA cB cH rmmbdbr.1 rmmbdbr.3 rmmbnhop wph vu cA cB cH
      rmmbdbr.1 rmmbdbr.3 rmmbnhss wph vu cA cB cH rmmbdbr.1 rmmbdbr.3 wph cB
      cH cfv cB cG cfv wph cA cc cB cH wph cH cA cc ccncf co wcel cA cc cH wf
      rmmbdbr.1 cA cc cH cncff syl rmmbdbr.3 ffvelcdmd rmmbdbr.6 rmmbdbr.5
      rmmba1 rmmbnhat rmmbdbr.7 wph vx vu cA cB cH rmmbdbr.1 rmmbdbr.3
      rmmbnhel rmmblocal $.
  $( Membership in the domain of the derivative of the continuous root. $)
  rmmbdd $p |- ( ph -> B e. dom ( CC _D H ) ) $=
    wph cB cB cc cG cdv co cfv cB cH cfv cB cH cfv caddc co cdiv co cA cc cc
      cH cdv co rmmbdbr.3 wph cB cB cc cG cdv co cfv cB cH cfv cB cH cfv caddc
      co cdiv co cc cH cdv co wbr cB cc cG cdv co cfv cB cH cfv cB cH cfv
      caddc co cdiv co cc wcel wph vx cA cB cG cH rmmbdbr.1 rmmbdbr.2
      rmmbdbr.3 rmmbdbr.4 rmmbdbr.5 rmmbdbr.6 rmmbdbr.7 rmmbdbr wph cA cB cB
      cc cG cdv co cfv cB cH cfv cB cH cfv caddc co cdiv co cc cH cc cc wss
      wph cc ssid a1i wph cH cA cc ccncf co wcel cA cc cH wf rmmbdbr.1 cA cc
      cH cncff syl wph cH cA cc ccncf co wcel cA cc wss rmmbdbr.1 cA cc cH
      cncfrss syl dvcl mpdan wph vx cA cB cG cH rmmbdbr.1 rmmbdbr.2 rmmbdbr.3
      rmmbdbr.4 rmmbdbr.5 rmmbdbr.6 rmmbdbr.7 rmmbdbr breldmd $.
  $( The complex derivative is the derivative of the square divided by twice
    the value of the root. $)
  rmmbder $p |- ( ph -> ( ( CC _D H ) ` B ) = ( ( ( CC _D G ) ` B ) / ( ( H `
    B ) + ( H ` B ) ) ) ) $=
    wph cB cB cc cG cdv co cfv cB cH cfv cB cH cfv caddc co cdiv co cc cH cdv
      co wbr cB cc cH cdv co cfv cB cc cG cdv co cfv cB cH cfv cB cH cfv caddc
      co cdiv co wceq wph vx cA cB cG cH rmmbdbr.1 rmmbdbr.2 rmmbdbr.3
      rmmbdbr.4 rmmbdbr.5 rmmbdbr.6 rmmbdbr.7 rmmbdbr cc cH cdv co wfun cB cB
      cc cG cdv co cfv cB cH cfv cB cH cfv caddc co cdiv co cc cH cdv co wbr
      cB cc cH cdv co cfv cB cc cG cdv co cfv cB cH cfv cB cH cfv caddc co
      cdiv co wceq wi cc cH cdv co cdm cc cc cH cdv co wf cc cH cdv co wfun cH
      dvfcn cc cH cdv co cdm cc cc cH cdv co ffun ax-mp cB cB cc cG cdv co cfv
      cB cH cfv cB cH cfv caddc co cdiv co cc cH cdv co funbrfv ax-mp syl $.
$}

${
  $d x ph $.
  $d x A $.
  $d x H $.
  $d x G $.
  $d y ph $.
  $d y A $.
  $d y H $.
  $d y G $.
  $d y x $.
  rmmbhol.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmmbhol.2 $e |- ( ph -> H e. ( A -cn-> CC ) ) $.
  rmmbhol.3 $e |- ( ph -> G : A --> CC ) $.
  rmmbhol.4 $e |- ( ph -> A C_ dom ( CC _D G ) ) $.
  rmmbhol.5 $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( G ` x ) ) $.
  rmmbhol.6 $e |- ( ( ph /\ x e. A ) -> ( G ` x ) =/= 0 ) $.
  $( A continuous square root of a nowhere-vanishing holomorphic function is
    holomorphic on the same open set. $)
  rmmbhol $p |- ( ph -> A C_ dom ( CC _D H ) ) $=
    wph vy cA cc cH cdv co cdm wph vy cv cA wcel vy cv cc cH cdv co cdm wcel
      wph vy cv cA wcel wa vx cA vy cv cG cH wph cH cA cc ccncf co wcel vy cv
      cA wcel rmmbhol.2 adantr wph cA cc cG wf vy cv cA wcel rmmbhol.3 adantr
      wph vy cv cA wcel simpr wph cA cc cG cdv co cdm vy cv rmmbhol.4 sselda
      wph vy cv cA wcel wa vx cv cG cfv cc0 wne vy cv cG cfv cc0 wne vx cA vy
      cv vx cv vy cv wceq vx cv cG cfv vy cv cG cfv cc0 vx cv vy cv cG fveq2
      neeq1d wph vx cv cG cfv cc0 wne vx cA wral vy cv cA wcel wph vx cv cG
      cfv cc0 wne vx cA rmmbhol.6 ralrimiva adantr wph vy cv cA wcel simpr
      rspcdva wph vy cv cA wcel wa vx cv cH cfv c2 cexp co vx cv cG cfv wceq
      vy cv cH cfv c2 cexp co vy cv cG cfv wceq vx cA vy cv vx cv vy cv wceq
      vx cv cH cfv c2 cexp co vy cv cH cfv c2 cexp co vx cv cG cfv vy cv cG
      cfv vx cv vy cv wceq vx cv cH cfv vy cv cH cfv c2 cexp vx cv vy cv cH
      fveq2 oveq1d vx cv vy cv cG fveq2 eqeq12d wph vx cv cH cfv c2 cexp co vx
      cv cG cfv wceq vx cA wral vy cv cA wcel wph vx cv cH cfv c2 cexp co vx
      cv cG cfv wceq vx cA rmmbhol.5 ralrimiva adantr wph vy cv cA wcel simpr
      rspcdva wph vy cv cA wcel wa wph vx cv cA wcel vx cv cH cfv c2 cexp co
      vx cv cG cfv wceq wph vy cv cA wcel simpl rmmbhol.5 sylan rmmbdd ex
      ssrdv $.
$}
