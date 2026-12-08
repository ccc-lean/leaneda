module add_tree4_pipe_tb;
  logic clk = 0;
  logic rst;
  logic rst_t;
  logic [8-1:0] a;
  logic [8-1:0] b;
  logic [8-1:0] c;
  logic [8-1:0] d;
  logic [8-1:0] y;
  logic [8-1:0] t_a;
  logic [8-1:0] t_b;
  logic [8-1:0] t_c;
  logic [8-1:0] t_d;
  logic [8-1:0] t_e_y;
  leaneda_examples_add_tree4_pipe dut (.clk(clk), .rst(rst), .a(a), .b(b), .c(c), .d(d), .y(y));
  always #5 clk = ~clk;
  integer tb_fd;
  integer tb_code;
  integer tb_k;
  integer tb_errs;
  logic tb_ok;
  initial begin
    tb_fd = $fopen("add_tree4_pipe.vectors", "r");
    if (tb_fd == 0) begin $display("VECTORS FAIL: cannot open vectors"); $finish; end
    tb_k = 0; tb_errs = 0; rst = 1; 
    while (!$feof(tb_fd)) begin
      @(negedge clk);
      tb_code = $fscanf(tb_fd, "%h %h %h %h %h %h", rst_t, t_a, t_b, t_c, t_d, t_e_y);
      if (tb_code == 6) begin
    rst = rst_t;
    a = t_a;
    b = t_b;
    c = t_c;
    d = t_d;
      #1;
      tb_ok = (tb_k >= 1);
          if (tb_ok && y !== t_e_y) begin $display("MISMATCH y k=%0d got=%h exp=%h", tb_k, y, t_e_y); tb_errs = tb_errs + 1; end
      tb_k = tb_k + 1;
      end
    end
    if (tb_errs == 0) $display("VECTORS PASS %0d cycles", tb_k);
    else $display("VECTORS FAIL %0d mismatches", tb_errs);
    $finish;
  end
endmodule
