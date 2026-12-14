${
  $d i n $.
  $d i ph $.
  $d i K $.
  $d i F $.
  $d n K $.
  rmscsubseq.1 $e |- ( ph -> F : NN --> RR ) $.
  rmscsubseq.2 $e |- ( ph -> F ~~> X ) $.
  rmscsubseq.3 $e |- ( ph -> K : NN --> NN ) $.
  rmscsubseq.4 $e |- ( ph -> A. n e. NN ( K ` ( n + 1 ) ) e. ( ZZ>= ` ( ( K `
    n ) + 1 ) ) ) $.
  $( A strictly increasing subsequence of a convergent real sequence retains
    its limit. $)
  rmscsubseq $p |- ( ph -> ( F o. K ) ~~> X ) $=
    wph cX vi cF cF cK ccom cK c1 cvv cvv cn wph vi nfv vi cF nfcv vi cF cK
      ccom nfcv vi cK nfcv nnuz c1 cz wcel wph 1z a1i wph cn cr cvv cF
      rmscsubseq.1 cn cvv wcel wph nnex a1i fexd wph vi cv cn wcel wa vi cv cF
      cfv wph vi cv cn wcel wa cn cr vi cv cF wph cn cr cF wf vi cv cn wcel
      rmscsubseq.1 adantr wph vi cv cn wcel simpr ffvelcdmd recnd rmscsubseq.2
      wph cn cn c1 cK rmscsubseq.3 c1 cn wcel wph 1nn a1i ffvelcdmd wph vi cv
      cn wcel wa vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv
      wcel vn cn wral vi cv c1 caddc co cK cfv vi cv cK cfv c1 caddc co cuz
      cfv wcel wph vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv
      wcel vn cn wral vi cv cn wcel rmscsubseq.4 adantr wph vi cv cn wcel wa
      vi cv cn wcel vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv
      wcel vn cn wral vi cv c1 caddc co cK cfv vi cv cK cfv c1 caddc co cuz
      cfv wcel wi wph vi cv cn wcel simpr vn cv c1 caddc co cK cfv vn cv cK
      cfv c1 caddc co cuz cfv wcel vi cv c1 caddc co cK cfv vi cv cK cfv c1
      caddc co cuz cfv wcel vn vi cv cn vn cv vi cv wceq vn cv c1 caddc co cK
      cfv vi cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv vi cv cK
      cfv c1 caddc co cuz cfv vn cv vi cv wceq vn cv c1 caddc co vi cv c1
      caddc co cK vn cv vi cv wceq vn cv vi cv c1 caddc vn cv vi cv wceq id
      oveq1d fveq2d vn cv vi cv wceq vn cv cK cfv c1 caddc co vi cv cK cfv c1
      caddc co cuz vn cv vi cv wceq vn cv cK cfv vi cv cK cfv c1 caddc vn cv
      vi cv wceq vn cv vi cv cK vn cv vi cv wceq id fveq2d oveq1d fveq2d
      eleq12d rspcv syl mpd wph cn cr cvv cF cK ccom wph cn cn cr cF cK
      rmscsubseq.1 rmscsubseq.3 fcod cn cvv wcel wph nnex a1i fexd wph vi cv
      cn wcel wa cn cn vi cv cF cK wph cn cn cK wf vi cv cn wcel rmscsubseq.3
      adantr wph vi cv cn wcel simpr fvco3d climsuse $.
$}

${
  $d n K $.
  rmscsuniq.1 $e |- ( ph -> M : C --> RR ) $.
  rmscsuniq.2 $e |- ( ph -> F : NN --> C ) $.
  rmscsuniq.3 $e |- ( ph -> ( M o. F ) ~~> X ) $.
  rmscsuniq.4 $e |- ( ph -> K : NN --> NN ) $.
  rmscsuniq.5 $e |- ( ph -> A. n e. NN ( K ` ( n + 1 ) ) e. ( ZZ>= ` ( ( K ` n
    ) + 1 ) ) ) $.
  rmscsuniq.6 $e |- ( ph -> Z e. C ) $.
  rmscsuniq.7 $e |- ( ph -> ( M o. ( F o. K ) ) ~~> ( M ` Z ) ) $.
  $( If a convergent scalar sequence admits a subsequence converging to an
    attained value, its own limit is attained. $)
  rmscsuniq $p |- ( ph -> X e. ran M ) $=
    wph cX cZ cM cfv cM crn wph cM cF cK ccom ccom cX cli wbr cM cF cK ccom
      ccom cZ cM cfv cli wbr cX cZ cM cfv wceq wph cM cF cK ccom ccom cM cF
      ccom cK ccom cX cli cM cF cK coass wph vn cM cF ccom cK cX wph cn cC cr
      cM cF rmscsuniq.1 rmscsuniq.2 fcod rmscsuniq.3 rmscsuniq.4 rmscsuniq.5
      rmscsubseq eqbrtrrid rmscsuniq.7 cX cZ cM cfv cM cF cK ccom ccom climuni
      syl2anc wph cC cZ cM wph cC cr cM rmscsuniq.1 ffnd rmscsuniq.6 fnfvelrnd
      eqeltrd $.
$}

${
  $d n k z $.
  $d k ph $.
  $d k M $.
  $d k F $.
  $d k C $.
  $d k X $.
  $d z ph $.
  $d z M $.
  $d z F $.
  $d z C $.
  $d z X $.
  rmscsatt.1 $e |- ( ph -> M : C --> RR ) $.
  rmscsatt.2 $e |- ( ph -> F : NN --> C ) $.
  rmscsatt.3 $e |- ( ph -> ( M o. F ) ~~> X ) $.
  rmscsatt.4 $e |- ( ph -> E. k E. z e. C ( k : NN --> NN /\ A. n e. NN ( k `
    ( n + 1 ) ) e. ( ZZ>= ` ( ( k ` n ) + 1 ) ) /\ ( M o. ( F o. k ) ) ~~> ( M
    ` z ) ) ) $.
  $( Attainment follows from the existence of a convergent subsequence whose
    limit is a value of the functional. $)
  rmscsatt $p |- ( ph -> X e. ran M ) $=
    wph cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co
      cuz cfv wcel vn cn wral cM cF vk cv ccom ccom vz cv cM cfv cli wbr w3a
      vz cC wrex vk wex cX cM crn wcel rmscsatt.4 wph cn cn vk cv wf vn cv c1
      caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral
      cM cF vk cv ccom ccom vz cv cM cfv cli wbr w3a vz cC wrex cX cM crn wcel
      vk wph cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1
      caddc co cuz cfv wcel vn cn wral cM cF vk cv ccom ccom vz cv cM cfv cli
      wbr w3a cX cM crn wcel vz cC wph vz cv cC wcel wa cn cn vk cv wf vn cv
      c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn
      wral cM cF vk cv ccom ccom vz cv cM cfv cli wbr w3a wa cC vn cF vk cv cM
      cX vz cv wph vz cv cC wcel wa cC cr cM wf cn cn vk cv wf vn cv c1 caddc
      co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral cM cF
      vk cv ccom ccom vz cv cM cfv cli wbr w3a wph cC cr cM wf vz cv cC wcel
      rmscsatt.1 adantr adantr wph vz cv cC wcel wa cn cC cF wf cn cn vk cv wf
      vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn
      cn wral cM cF vk cv ccom ccom vz cv cM cfv cli wbr w3a wph cn cC cF wf
      vz cv cC wcel rmscsatt.2 adantr adantr wph vz cv cC wcel wa cM cF ccom
      cX cli wbr cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1
      caddc co cuz cfv wcel vn cn wral cM cF vk cv ccom ccom vz cv cM cfv cli
      wbr w3a wph cM cF ccom cX cli wbr vz cv cC wcel rmscsatt.3 adantr adantr
      wph vz cv cC wcel wa cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk
      cv cfv c1 caddc co cuz cfv wcel vn cn wral cM cF vk cv ccom ccom vz cv
      cM cfv cli wbr w3a wa cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv
      vk cv cfv c1 caddc co cuz cfv wcel vn cn wral cM cF vk cv ccom ccom vz
      cv cM cfv cli wbr wph vz cv cC wcel wa cn cn vk cv wf vn cv c1 caddc co
      vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral cM cF vk
      cv ccom ccom vz cv cM cfv cli wbr w3a simpr simp1d wph vz cv cC wcel wa
      cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co
      cuz cfv wcel vn cn wral cM cF vk cv ccom ccom vz cv cM cfv cli wbr w3a
      wa cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc
      co cuz cfv wcel vn cn wral cM cF vk cv ccom ccom vz cv cM cfv cli wbr
      wph vz cv cC wcel wa cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk
      cv cfv c1 caddc co cuz cfv wcel vn cn wral cM cF vk cv ccom ccom vz cv
      cM cfv cli wbr w3a simpr simp2d wph vz cv cC wcel wa vz cv cC wcel cn cn
      vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv
      wcel vn cn wral cM cF vk cv ccom ccom vz cv cM cfv cli wbr w3a wph vz cv
      cC wcel simpr adantr wph vz cv cC wcel wa cn cn vk cv wf vn cv c1 caddc
      co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral cM cF
      vk cv ccom ccom vz cv cM cfv cli wbr w3a wa cn cn vk cv wf vn cv c1
      caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral
      cM cF vk cv ccom ccom vz cv cM cfv cli wbr wph vz cv cC wcel wa cn cn vk
      cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv
      wcel vn cn wral cM cF vk cv ccom ccom vz cv cM cfv cli wbr w3a simpr
      simp3d rmscsuniq rexlimdva2 exlimdv mpd $.
$}

${
  $d f i y $.
  $d f M $.
  $d f C $.
  $d f G $.
  $d i M $.
  $d i C $.
  $d i G $.
  $d y M $.
  $d y C $.
  $d y G $.
  $d i ph $.
  rmscschoose.1 $e |- ( ph -> M : C --> RR ) $.
  rmscschoose.2 $e |- ( ph -> G : NN --> ran M ) $.
  $( Lift a sequence in the range by selecting a preimage for each positive
    integer. $)
  rmscschoose $p |- ( ph -> E. f ( f : NN --> C /\ A. i e. NN ( M ` ( f ` i )
    ) = ( G ` i ) ) ) $=
    wph vy cv cM cfv vi cv cG cfv wceq vy cC wrex vi cn wral cn cC vf cv wf vi
      cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn wral wa vf wex wph vy cv cM
      cfv vi cv cG cfv wceq vy cC wrex vi cn wph vi cv cn wcel wa vi cv cG cfv
      cM crn wcel vy cv cM cfv vi cv cG cfv wceq vy cC wrex wph vi cv cn wcel
      wa cn cM crn vi cv cG wph cn cM crn cG wf vi cv cn wcel rmscschoose.2
      adantr wph vi cv cn wcel simpr ffvelcdmd wph vi cv cn wcel wa cM cC wfn
      vi cv cG cfv cM crn wcel vy cv cM cfv vi cv cG cfv wceq vy cC wrex wb
      wph vi cv cn wcel wa cC cr cM wph cC cr cM wf vi cv cn wcel
      rmscschoose.1 adantr ffnd vy cC vi cv cG cfv cM fvelrnb syl mpbid
      ralrimiva vy cv cM cfv vi cv cG cfv wceq vi cv vf cv cfv cM cfv vi cv cG
      cfv wceq vi vy cn cC vf nnex vy cv vi cv vf cv cfv wceq vy cv cM cfv vi
      cv vf cv cfv cM cfv vi cv cG cfv vy cv vi cv vf cv cfv wceq vy cv vi cv
      vf cv cfv cM vy cv vi cv vf cv cfv wceq id fveq2d eqeq1d ac6s syl $.
$}

${
  $d i j $.
  $d i F $.
  $d i G $.
  $d i M $.
  $d i C $.
  $d j F $.
  $d j G $.
  $d j M $.
  $d j C $.
  $d j ph $.
  rmscscompose.1 $e |- ( ph -> M : C --> RR ) $.
  rmscscompose.2 $e |- ( ph -> F : NN --> C ) $.
  rmscscompose.3 $e |- ( ph -> G : NN --> ran M ) $.
  rmscscompose.4 $e |- ( ph -> A. i e. NN ( M ` ( F ` i ) ) = ( G ` i ) ) $.
  $( Pointwise lifting gives equality with the composite sequence. $)
  rmscscompose $p |- ( ph -> ( M o. F ) = G ) $=
    wph vj cn cM cF ccom cG wph cn cr cM cF ccom wph cn cC cr cM cF
      rmscscompose.1 rmscscompose.2 fcod ffnd wph cn cM crn cG rmscscompose.3
      ffnd wph vj cv cn wcel wa vj cv cM cF ccom cfv vj cv cF cfv cM cfv vj cv
      cG cfv wph vj cv cn wcel wa cn cC vj cv cM cF wph cn cC cF wf vj cv cn
      wcel rmscscompose.2 adantr wph vj cv cn wcel simpr fvco3d wph vj cv cn
      wcel wa vi cv cF cfv cM cfv vi cv cG cfv wceq vi cn wral vj cv cF cfv cM
      cfv vj cv cG cfv wceq wph vi cv cF cfv cM cfv vi cv cG cfv wceq vi cn
      wral vj cv cn wcel rmscscompose.4 adantr wph vj cv cn wcel wa vj cv cn
      wcel vi cv cF cfv cM cfv vi cv cG cfv wceq vi cn wral vj cv cF cfv cM
      cfv vj cv cG cfv wceq wi wph vj cv cn wcel simpr vi cv cF cfv cM cfv vi
      cv cG cfv wceq vj cv cF cfv cM cfv vj cv cG cfv wceq vi vj cv cn vi cv
      vj cv wceq vi cv cF cfv cM cfv vj cv cF cfv cM cfv vi cv cG cfv vj cv cG
      cfv vi cv vj cv wceq vi cv cF cfv vj cv cF cfv cM vi cv vj cv wceq vi cv
      vj cv cF vi cv vj cv wceq id fveq2d fveq2d vi cv vj cv wceq vi cv vj cv
      cG vi cv vj cv wceq id fveq2d eqeq12d rspcv syl mpd eqtrd eqfnfvd $.
$}

${
  $d f i k z n $.
  $d f ph $.
  $d f M $.
  $d f C $.
  $d f G $.
  $d f X $.
  $d i ph $.
  $d i M $.
  $d i C $.
  $d i G $.
  $d i X $.
  $d k ph $.
  $d k M $.
  $d k C $.
  $d k G $.
  $d k X $.
  $d z ph $.
  $d z M $.
  $d z C $.
  $d z G $.
  $d z X $.
  rmscsclosedpoint.1 $e |- ( ph -> M : C --> RR ) $.
  rmscsclosedpoint.2 $e |- ( ( ph /\ f : NN --> C ) -> E. k E. z e. C ( k : NN
    --> NN /\ A. n e. NN ( k ` ( n + 1 ) ) e. ( ZZ>= ` ( ( k ` n ) + 1 ) ) /\
    ( M o. ( f o. k ) ) ~~> ( M ` z ) ) ) $.
  rmscsclosedpoint.3 $e |- ( ph -> G : NN --> ran M ) $.
  rmscsclosedpoint.4 $e |- ( ph -> G ~~> X ) $.
  $( Every convergent sequence in the range has its limit there, using the
    subsequence criterion on its lift. $)
  rmscsclosedpoint $p |- ( ph -> X e. ran M ) $=
    wph cn cC vf cv wf vi cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn wral wa
      vf wex cX cM crn wcel wph cC vf vi cG cM rmscsclosedpoint.1
      rmscsclosedpoint.3 rmscschoose wph cn cC vf cv wf vi cv vf cv cfv cM cfv
      vi cv cG cfv wceq vi cn wral wa cX cM crn wcel vf wph cn cC vf cv wf vi
      cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn wral wa cX cM crn wcel wph
      cn cC vf cv wf vi cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn wral wa wa
      vz cC vk vn vf cv cM cX wph cC cr cM wf cn cC vf cv wf vi cv vf cv cfv
      cM cfv vi cv cG cfv wceq vi cn wral wa rmscsclosedpoint.1 adantr wph cn
      cC vf cv wf vi cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn wral wa wa cn
      cC vf cv wf vi cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn wral wph cn
      cC vf cv wf vi cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn wral wa simpr
      simpld wph cn cC vf cv wf vi cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn
      wral wa wa cM vf cv ccom cG cX cli wph cn cC vf cv wf vi cv vf cv cfv cM
      cfv vi cv cG cfv wceq vi cn wral wa wa cC vi vf cv cG cM wph cC cr cM wf
      cn cC vf cv wf vi cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn wral wa
      rmscsclosedpoint.1 adantr wph cn cC vf cv wf vi cv vf cv cfv cM cfv vi
      cv cG cfv wceq vi cn wral wa wa cn cC vf cv wf vi cv vf cv cfv cM cfv vi
      cv cG cfv wceq vi cn wral wph cn cC vf cv wf vi cv vf cv cfv cM cfv vi
      cv cG cfv wceq vi cn wral wa simpr simpld wph cn cM crn cG wf cn cC vf
      cv wf vi cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn wral wa
      rmscsclosedpoint.3 adantr wph cn cC vf cv wf vi cv vf cv cfv cM cfv vi
      cv cG cfv wceq vi cn wral wa wa cn cC vf cv wf vi cv vf cv cfv cM cfv vi
      cv cG cfv wceq vi cn wral wph cn cC vf cv wf vi cv vf cv cfv cM cfv vi
      cv cG cfv wceq vi cn wral wa simpr simprd rmscscompose wph cG cX cli wbr
      cn cC vf cv wf vi cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn wral wa
      rmscsclosedpoint.4 adantr eqbrtrd wph cn cC vf cv wf vi cv vf cv cfv cM
      cfv vi cv cG cfv wceq vi cn wral wa wa wph cn cC vf cv wf wa cn cn vk cv
      wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel
      vn cn wral cM vf cv vk cv ccom ccom vz cv cM cfv cli wbr w3a vz cC wrex
      vk wex wph cn cC vf cv wf vi cv vf cv cfv cM cfv vi cv cG cfv wceq vi cn
      wral wa wa wph cn cC vf cv wf wph cn cC vf cv wf vi cv vf cv cfv cM cfv
      vi cv cG cfv wceq vi cn wral wa simpl wph cn cC vf cv wf vi cv vf cv cfv
      cM cfv vi cv cG cfv wceq vi cn wral wa wa cn cC vf cv wf vi cv vf cv cfv
      cM cfv vi cv cG cfv wceq vi cn wral wph cn cC vf cv wf vi cv vf cv cfv
      cM cfv vi cv cG cfv wceq vi cn wral wa simpr simpld jca
      rmscsclosedpoint.2 syl rmscsatt ex exlimdv mpd $.
$}

${
  $d f k z n x g $.
  $d f ph $.
  $d f M $.
  $d f C $.
  $d k ph $.
  $d k M $.
  $d k C $.
  $d z ph $.
  $d z M $.
  $d z C $.
  $d x ph $.
  $d x M $.
  $d x C $.
  $d g ph $.
  $d g M $.
  $d g C $.
  rmscscl.1 $e |- ( ph -> M : C --> RR ) $.
  rmscscl.2 $e |- ( ( ph /\ f : NN --> C ) -> E. k E. z e. C ( k : NN --> NN
    /\ A. n e. NN ( k ` ( n + 1 ) ) e. ( ZZ>= ` ( ( k ` n ) + 1 ) ) /\ ( M o.
    ( f o. k ) ) ~~> ( M ` z ) ) ) $.
  $( The scalar range is closed when along a subsequence of every sequence in
    the domain the functional converges to an attained value. $)
  rmscscl $p |- ( ph -> ran M e. ( Clsd ` ( topGen ` ran (,) ) ) ) $=
    wph cM crn cioo crn ctg cfv ccld cfv wcel cn cM crn vg cv wf vg cv vx cv
      cioo crn ctg cfv clm cfv wbr wa vx cv cM crn wcel wi vg wal vx wal wph
      cn cM crn vg cv wf vg cv vx cv cioo crn ctg cfv clm cfv wbr wa vx cv cM
      crn wcel wi vg wal vx wph cn cM crn vg cv wf vg cv vx cv cioo crn ctg
      cfv clm cfv wbr wa vx cv cM crn wcel wi vg wph cn cM crn vg cv wf vg cv
      vx cv cioo crn ctg cfv clm cfv wbr wa vx cv cM crn wcel wph cn cM crn vg
      cv wf vg cv vx cv cioo crn ctg cfv clm cfv wbr wa wa vz cC vf vk vn vg
      cv cM vx cv wph cC cr cM wf cn cM crn vg cv wf vg cv vx cv cioo crn ctg
      cfv clm cfv wbr wa rmscscl.1 adantr wph cn cC vf cv wf cn cn vk cv wf vn
      cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn
      wral cM vf cv vk cv ccom ccom vz cv cM cfv cli wbr w3a vz cC wrex vk wex
      cn cM crn vg cv wf vg cv vx cv cioo crn ctg cfv clm cfv wbr wa rmscscl.2
      adantlr wph cn cM crn vg cv wf vg cv vx cv cioo crn ctg cfv clm cfv wbr
      wa wa cn cM crn vg cv wf vg cv vx cv cioo crn ctg cfv clm cfv wbr wph cn
      cM crn vg cv wf vg cv vx cv cioo crn ctg cfv clm cfv wbr wa simpr simpld
      wph cn cM crn vg cv wf vg cv vx cv cioo crn ctg cfv clm cfv wbr wa wa vg
      cv vx cv cioo crn ctg cfv clm cfv wbr vg cv vx cv cli wbr wph cn cM crn
      vg cv wf vg cv vx cv cioo crn ctg cfv clm cfv wbr wa wa cn cM crn vg cv
      wf vg cv vx cv cioo crn ctg cfv clm cfv wbr wph cn cM crn vg cv wf vg cv
      vx cv cioo crn ctg cfv clm cfv wbr wa simpr simprd wph cn cM crn vg cv
      wf vg cv vx cv cioo crn ctg cfv clm cfv wbr wa wa vx cv cioo crn ctg cfv
      clm cfv vg cv c1 cn cioo crn ctg cfv clm cfv eqid nnuz wph c1 cz wcel cn
      cM crn vg cv wf vg cv vx cv cioo crn ctg cfv clm cfv wbr wa c1 cz wcel
      wph 1z a1i adantr wph cn cM crn vg cv wf vg cv vx cv cioo crn ctg cfv
      clm cfv wbr wa wa cn cM crn cr vg cv wph cn cM crn vg cv wf vg cv vx cv
      cioo crn ctg cfv clm cfv wbr wa wa cn cM crn vg cv wf vg cv vx cv cioo
      crn ctg cfv clm cfv wbr wph cn cM crn vg cv wf vg cv vx cv cioo crn ctg
      cfv clm cfv wbr wa simpr simpld wph cn cM crn vg cv wf vg cv vx cv cioo
      crn ctg cfv clm cfv wbr wa wa cC cr cM wph cC cr cM wf cn cM crn vg cv
      wf vg cv vx cv cioo crn ctg cfv clm cfv wbr wa rmscscl.1 adantr frnd
      fssd climreeq mpbid rmscsclosedpoint ex alrimiv alrimiv wph cabs cmin
      ccom cr cr cxp cres cr cxmet cfv wcel cM crn cr wss cM crn cioo crn ctg
      cfv ccld cfv wcel cn cM crn vg cv wf vg cv vx cv cioo crn ctg cfv clm
      cfv wbr wa vx cv cM crn wcel wi vg wal vx wal wb cabs cmin ccom cr cr
      cxp cres cr cxmet cfv wcel wph cabs cmin ccom cr cr cxp cres cabs cmin
      ccom cr cr cxp cres eqid rexmet a1i wph cC cr cM rmscscl.1 frnd vx cabs
      cmin ccom cr cr cxp cres cM crn vg cioo crn ctg cfv cr cabs cmin ccom cr
      cr cxp cres cabs cmin ccom cr cr cxp cres cmopn cfv cabs cmin ccom cr cr
      cxp cres eqid cabs cmin ccom cr cr cxp cres cmopn cfv eqid tgioo metcld
      syl2anc mpbird $.
$}
