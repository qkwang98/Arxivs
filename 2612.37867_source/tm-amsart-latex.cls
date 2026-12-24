% The document class used for conversion from TeXmacs to LaTeX.

\def\fileversion{0.1}
\def\filedate{2024/01/19}

\ProvidesClass{tm-amsart-latex}[\filedate Version \fileversion]

\LoadClass{amsart}
\RequirePackage[english]{babel}
\RequirePackage[utf8]{inputenc}
\RequirePackage[T1]{fontenc}
\RequirePackage[lmargin=1in,rmargin=1in]{geometry}
\RequirePackage{amsthm}
\RequirePackage{amssymb,amsaddr,graphicx,enumerate,hyperref,mathtools,latexsym,stmaryrd}
\RequirePackage{slashed}
\RequirePackage{float}
\RequirePackage[all]{xy}
\RequirePackage{tikz-cd}
\RequirePackage{enumitem}
\RequirePackage[capitalise]{cleveref}
%%%%%%%%%% Contents of useful.sty (inlined)
\RequirePackage{relsize}
\RequirePackage[bbgreekl]{mathbbol}
\RequirePackage{amsfonts}
\DeclareSymbolFontAlphabet{\mathbb}{AMSb} %to ensure that the meaning of \mathbb does not change
\DeclareSymbolFontAlphabet{\mathbbl}{bbold} 

\newcommand\Prism{\mathlarger{\mathbbl{\Delta}}}
\newcommand\hatPrism{\mathlarger{\widehat{\mathbbl{\Delta}}}}
\newcommand\barPrism{\mathlarger{\overline{\mathbbl{\Delta}}}}
\newcommand\hatbarPrism{\mathlarger{\widehat{\overline{\mathbbl{\Delta}}}}}
\newcommand\bigwedgestar{\bigwedge\nolimits}
\newcommand\solid{\mathsmaller{\blacksquare}}
\newcommand\varsolid{\mathsmaller{\box}}
\DeclareMathOperator\iRHom{\mathcal{RH}\mathit{om}}
\DeclareMathOperator\iHom{\mathcal H\mathit{om}}
\DeclareMathOperator\iExt{\mathcal E\mathit{xt}}
\DeclareMathOperator\iEnd{\mathcal E\mathit{nd}}
\newcommand\pparen[1]{(\!({#1})\!)}
\DeclareMathOperator\dltAlg{\delta Alg}
\newcommand\RP{\mathbb{RP}}
\newcommand\CP{\mathbb{CP}}
\newcommand\DHod{\slashed D}
\newcommand\FL{FL}
%%%%%%%%%% End of useful.sty contents

%%%%%%%%%% Start TeXmacs macros
%\catcode`\>=\active \def>{
%\fontencoding{T1}\selectfont\symbol{62}\fontencoding{\encodingdefault}}
\newcommand{\TeXmacs}{T\kern-.1667em\lower.5ex\hbox{E}\kern-.125emX\kern-.1em\lower.5ex\hbox{\textsc{m\kern-.05ema\kern-.125emc\kern-.05ems}}}
\newcommand{\assign}{:=}
\newcommand{\backassign}{=:}
\newcommand{\barsuchthat}{|}
\newcommand{\cdummy}{\cdot}
\newcommand{\citetexmacs}[1]{This document has been written using GNU {\TeXmacs} \cite{#1}.}
\newcommand{\divides}{\mathrel{|}}
\newcommand{\dueto}[1]{\textup{\textbf{(#1) }}}
\newcommand{\infixand}{\text{ and }}
\newcommand{\infixor}{\text{ or }}
\newcommand{\longequal}{{=\!\!=}}
\newcommand{\longdownarrow}{{\mbox{\rotatebox[origin=c]{-90}{$\longrightarrow$}}}}
\newcommand{\longdownequal}{{\mbox{\rotatebox[origin=c]{-90}{$\longequal$}}}}
\newcommand{\longhookrightarrow}{{\lhook\joinrel\relbar\joinrel\rightarrow}}
\newcommand{\longrightleftarrows}{\mathrel{\substack{\longrightarrow\\[-0.6ex]\longleftarrow}}}
\newcommand{\longrightrightarrows}{\mathrel{\substack{\longrightarrow\\[-0.6ex]\longrightarrow}}}
\newcommand{\longuparrow}{{\mbox{\rotatebox[origin=c]{90}{$\longrightarrow$}}}}
%\newcommand{\mapsfrom}{{\mbox{\rotatebox[origin=c]{180}{$\mapsto$}}}} % Furnished by `stmaryrd` package
\newcommand{\mathd}{\mathrm{d}}
\newcommand{\nin}{\not\in}
\newcommand{\nobracket}{}
\newcommand{\nocomma}{}
\newcommand{\nosymbol}{\mathord{}}
\newcommand{\of}{:}
\newcommand{\suchthat}{:}
%\newcommand{\tmaffiliation}[1]{\\ #1}
\newcommand{\tmaffiliation}[1]{\address{#1}}
\newcommand{\tmdfn}[1]{\textit{#1}}
\newcommand{\tmem}[1]{{\em #1\/}}
%\newcommand{\tmemail}[1]{\\ \textit{Email:} \texttt{#1}}
\newcommand{\tmemail}[1]{\email{#1}}
\newcommand{\tmmathbf}[1]{\ensuremath{\boldsymbol{#1}}}
\newcommand{\tmname}[1]{\textsc{#1}}
\newcommand{\tmnote}[1]{\thanks{\textit{Note:} #1}}
\newcommand{\tmop}[1]{\ensuremath{\operatorname{#1}}}
\newcommand{\tmtextit}[1]{\textit{#1}}
\newcommand{\tmstrong}[1]{\textbf{#1}}
\newenvironment{enumerateroman}{\begin{enumerate}[i.] }{\end{enumerate}}
\newenvironment{proof*}[1]{\noindent\textbf{#1\ }}{\hspace*{\fill}$\Box$\medskip}
\newenvironment{quoteenv}{\begin{quote} }{\end{quote}}
\newcounter{nnacknowledgments}
\def\thennacknowledgments{\unskip}
{\theoremstyle{remark}\newtheorem{acknowledgments*}[nnacknowledgments]{Acknowledgments}}
% Important for production
% Keep the \crefalias hooks below for environments sharing the corollary counter.
% With some LaTeX/cleveref versions, removing them can silently change reference
% names (e.g. Lemma to Corollary) even when numbers and links remain correct.
% If you change the shared counter, update the aliases and check the reference
% names in the typeset proofs.
\newtheorem{corollary}{Corollary}[section]
%\newtheorem{definition}{Definition}

{\theoremstyle{definition}\newtheorem{definition}[corollary]{Definition}}
\AddToHook{env/definition/begin}{\crefalias{corollary}{definition}}

\newcounter{nndefinition}
\def\thenndefinition{\unskip}
\newtheorem{definition*}[nndefinition]{Definition}

{\theoremstyle{remark}\newtheorem{example}[corollary]{Example}}
\AddToHook{env/example/begin}{\crefalias{corollary}{example}}

\newcounter{nnexample}
\def\thennexample{\unskip}
{\theoremstyle{remark}\newtheorem{example*}[nnexample]{Example}}

\newtheorem{lemma}[corollary]{Lemma}
\AddToHook{env/lemma/begin}{\crefalias{corollary}{lemma}}

\newcounter{nnlemma}
\def\thennlemma{\unskip}
\newtheorem{lemma*}[nnlemma]{Lemma}
\newcommand{\nonconverted}[1]{
  \ifcsname#1\endcsname
    \csname#1\endcsname
  \else
    \errmessage{\backslash#1 is not defined}
  \fi
}
\DeclareRobustCommand\longtwoheadrightarrow
  {\relbar\joinrel\twoheadrightarrow}

\newtheorem{notation}[corollary]{Notation}
\AddToHook{env/notation/begin}{\crefalias{corollary}{notation}}

\newtheorem{proposition}[corollary]{Proposition}
\AddToHook{env/proposition/begin}{\crefalias{corollary}{proposition}}

{\theoremstyle{definition}\newtheorem{question}[corollary]{Question}}
\AddToHook{env/question/begin}{\crefalias{corollary}{question}}

{\theoremstyle{remark}\newtheorem{remark}[corollary]{Remark}}
\AddToHook{env/remark/begin}{\crefalias{corollary}{remark}}

\newcounter{nnremark}
\def\thennremark{\unskip}
{\theoremstyle{remark}\newtheorem{remark*}[nnremark]{Remark}}

\newtheorem{theorem}[corollary]{Theorem}
\AddToHook{env/theorem/begin}{\crefalias{corollary}{theorem}}

{\theoremstyle{definition}\newtheorem{construction}[corollary]{Construction}}
\AddToHook{env/construction/begin}{\crefalias{corollary}{construction}}

\newcounter{nnfunding}
\def\thennfunding{\unskip}
{\theoremstyle{remark}\newtheorem{funding*}[nnfunding]{Funding}}
\newcommand\fundingstar[1]{\begin{funding*}{#1}\end{funding*}}

\newcounter{nntheorem}
\def\thenntheorem{\unskip}
\newtheorem{theorem*}[nntheorem]{Theorem}

{\theoremstyle{remark}\newtheorem{warning}[corollary]{Warning}}
\AddToHook{env/warning/begin}{\crefalias{corollary}{warning}}
\newcommand\tmdate\today
%%%%%%%%%% End TeXmacs macros

\renewcommand{\datename}{\textit{Date}:}

%\IfFileExists{./imrn.flag}{%
%  \AddToHook{begindocument/end}{%
%    \RenewDocumentCommand{\footnote}{o +m}{%
%      \unskip\space{(\ignorespaces##2\unskip)}%
%    }%
%  }%
%}{}

\ExplSyntaxOn

\tl_new:N \l__imrn_footnote_tl

\IfFileExists{./imrn.flag}{
  \AddToHook{begindocument/end}{
    \RenewDocumentCommand{\footnote}{o +m}{
      \group_begin:
        % Keep the original tokens without expanding macros.
        \tl_set:Nn \l__imrn_footnote_tl {##2}

        % Trim outer spaces, then remove one final period.
        \tl_trim_spaces:N \l__imrn_footnote_tl
        \regex_replace_once:nnN
          { \. \Z } {} \l__imrn_footnote_tl

        % Print the result as parenthetical inline text.
        \unskip\space(\tl_use:N \l__imrn_footnote_tl\unskip)
      \group_end:
    }
  }
}{}

\ExplSyntaxOff

\emergencystretch 3em
